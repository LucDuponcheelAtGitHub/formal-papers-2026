# A Family of Hurwitz Polynomial Vector Fields in $\mathbb{R}^3$ Having Non-Constant Periodic Orbits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Álvaro Castañeda and Salomón Rebollo-Perdomo, *"A family of Hurwitz polynomial vector fields in $\mathbb{R}^3$ having non-constant periodic orbits"*, `arXiv:2610.09176v1` (`version-final-v2.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A family of Hurwitz polynomial vector fields in $\mathbb{R}^3$ having non-constant periodic orbits*
- **Author(s)**: Álvaro Castañeda, Salomón Rebollo-Perdomo
- **Copyright**: Copyright © 2026 Álvaro Castañeda, Salomón Rebollo-Perdomo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.09176 (`arXiv:2610.09176v1`); arXiv `math.DS` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All formalizable definitions, lemmas, theorems, and remarks in `arXiv:2610.09176v1` (`version-final-v2.tex`) are formalized unconditionally under standard Lean axioms:

1. **Main Theorem (`Theorem \ref{main-theorem}`, `Papers.arxiv_2610_09176.main_theorem`)**:
   There exists an open neighborhood $U \subseteq (0, 1/500) \times (0, 1/6)$ of $(\mu_0, e_0) = (1/1000, 1/10)$ such that for every $(\mu, e) \in U$, the degree-5 polynomial vector field $F_{\mu,e}$ on $\mathbb{R}^3$ (`hurwitzFamilyField μ e`) has Jacobian $DF_{\mu,e}(x,y,z)$ with all eigenvalues in the open left half-plane at every point of $\mathbb{R}^3$, admits $0 \in \mathbb{R}^3$ as its unique singular point (which is locally asymptotically stable), and possesses **exact** two non-constant periodic orbits, both minimal-period $2\pi$-periodic and hyperbolic:
   - $\gamma_1 = \{(x,y,z) \in \mathbb{R}^3 : x^2 + y^2 = 1,\; z = -1/10\}$ (`innerPeriodicCircle`), of saddle type (`IsSaddlePeriodicOrbit`);
   - $\gamma_2 = \{(x,y,z) \in \mathbb{R}^3 : x^2 + y^2 = 4,\; z = -2/5\}$ (`outerPeriodicCircle`), locally asymptotically stable (`IsLocallyAsymptoticallyStableOrbit`).
2. **Resolution of Gasull's Problem 19 and Meisters's Question (`Problem \ref{prob:gasull}`)**:
   `meistersPolynomialPeriodicProblem3D_holds` and `gasullProblem19_holds` establish affirmative solutions to both the polynomial and $C^\infty$ 3D Hurwitz periodic-orbit problems, and `not_markusYamabeProperty_three` gives a polynomial counterexample to the three-dimensional Markus–Yamabe conjecture.
3. **Dynamical Properties of $F_{\mu,e}$ (`Lemma \ref{propiedades-dinamicas}`)**:
   `lemma_propiedades_dinamicas` proves equilibrium uniqueness and local asymptotic stability of $0$, explicit $2\pi$-periodic solutions on $\gamma_1$ and $\gamma_2$, Floquet monodromy characteristic polynomials via rotating-frame Dyson conjugation, hyperbolicity of $\gamma_1$ (saddle) and $\gamma_2$ (contracting), orbital Lyapunov and local asymptotic stability of $\gamma_2$ via the reduced $(r^2, z)$-system, and Bendixson–Dulac uniqueness of $\gamma_1$ and $\gamma_2$ for all $0 < \mu \le 588/6575$ and $e \in \mathbb{R}$.
4. **Rotational Invariance and Global Hurwitz Bounds (`Lemma \ref{invarianza-de-matriz-jacobiana}`, `Lemma \ref{Hurwitz-en-plano-xz}`, Section 3)**:
   `forall_isHurwitzStable_fderiv_hurwitzFamilyField_iff_xz` proves $SO(2)$-equivariance around the $z$-axis and reduces the global Hurwitz property on $\mathbb{R}^3$ to the plane $\{y = 0\}$. `isHurwitzVectorField_hurwitzFamilyField_base` verifies the Routh–Hurwitz inequalities at $(\mu_0, e_0) = (1/1000, 1/10)$, and `exists_open_region_hurwitz` extends positivity of the Routh–Hurwitz determinants uniformly over $\mathbb{R}^2$ to an open region $U \subseteq (0, 1/500) \times (0, 1/6)$.
5. **Higher-Dimensional Suspension (`Remark \ref{rem-nD-vec-field}`, `remark_nD_vector_field`)**:
   For every dimension $n > 3$ and $(\mu, e) \in U$, the suspended polynomial vector field $\widetilde{F}_{\mu,e}(x, y) = (F_{\mu,e}(x), -y)$ on $\mathbb{R}^n$ (`hurwitzFamilyFieldND n μ e`) is Hurwitz everywhere, has $0$ as its unique locally asymptotically stable equilibrium, and has exact two non-constant hyperbolic $2\pi$-periodic orbits $\widetilde{\gamma}_1 = \gamma_1 \times \{0\}$ (saddle) and $\widetilde{\gamma}_2 = \gamma_2 \times \{0\}$ (locally asymptotically stable), refuting `MarkusYamabeProperty n` for every $n \ge 3$ (`not_markusYamabeProperty_of_three_le`).
6. **Section 4 Nullcline & Spectrum Benchmarks**:
   `charpoly_fderiv_hurwitzFamilyField_zero` verifies the characteristic polynomial $(\lambda + 1)((\lambda + 100\mu/21)^2 + 1)$ of $DF_{\mu,e}(0)$, and `reducedPlanarField_nullcline_intersections` characterizes the intersections of the reduced cylindrical nullclines $\{z = -r^2/10\}$ and $\{21 r^4 - 125 r^2 + 400 z^2 + 100 = 0\}$ in $\{r > 0\}$ as exclusively $q_1 = (1, -1/10)$ and $q_2 = (2, -2/5)$. (Figures 1 and 2 in Section 4 are numerical phase-portrait illustrations and are not formalized as numerical plots.)

## Module Map

| Source Section / Label | Lean Module | Key Declarations |
| --- | --- | --- |
| Preliminaries, Floquet theory | [`Papers/arxiv_2610_09176/PeriodicOrbit.lean`](Papers/arxiv_2610_09176/PeriodicOrbit.lean) | `IsPolynomialVectorField`, `IsHurwitzVectorField`, `IsPeriodicODESol`, `IsNonconstPeriodicOrbit`, `MarkusYamabeProperty`, `GasullProblem19`, `MeistersPolynomialPeriodicProblem3D`, `monodromyCLM`, `IsHyperbolicPeriodicOrbit`, `IsSaddlePeriodicOrbit`, `IsOrbitallyLyapunovStable`, `IsLocallyAsymptoticallyStableOrbit`, `dysonSeriesLeft_conj_eq_exp_of_apply_eq_one` |
| Eq. `\eqref{campo-principal}`, Eq. `\eqref{eq:reduced}`, `Lemma \ref{invarianza-de-matriz-jacobiana}` | [`Papers/arxiv_2610_09176/FamilySymmetry.lean`](Papers/arxiv_2610_09176/FamilySymmetry.lean) | `hurwitzFamilyField`, `hurwitzFamilyMvPoly`, `innerPeriodicCircle`, `outerPeriodicCircle`, `reducedPlanarField`, `zAxisRotation`, `forall_isHurwitzStable_fderiv_hurwitzFamilyField_iff_xz`, `isHurwitzStable_fderiv_hurwitzFamilyField_xz_iff` |
| `Lemma \ref{Hurwitz-en-plano-xz}`, Section 3 Steps 1–3 | [`Papers/arxiv_2610_09176/RouthHurwitzBounds.lean`](Papers/arxiv_2610_09176/RouthHurwitzBounds.lean) | `charCoeff2_pos`, `charCoeff0_pos`, `isHurwitzVectorField_hurwitzFamilyField_base`, `exists_open_region_hurwitz` |
| `Lemma \ref{propiedades-dinamicas}` (equilibrium, Floquet, stability) | [`Papers/arxiv_2610_09176/OrbitStability.lean`](Papers/arxiv_2610_09176/OrbitStability.lean) | `hurwitzFamilyField_eq_zero_iff`, `isHurwitzStable_fderiv_hurwitzFamilyField_zero`, `isLocallyAsymptoticallyStable_hurwitzFamilyField_zero`, `isHyperbolicPeriodicOrbit_innerPeriodicCircle`, `isSaddlePeriodicOrbit_innerPeriodicCircle`, `isHyperbolicPeriodicOrbit_outerPeriodicCircle`, `isLocallyAsymptoticallyStableOrbit_outerPeriodicCircle` |
| `Lemma \ref{propiedades-dinamicas}` (Bendixson–Dulac uniqueness) | [`Papers/arxiv_2610_09176/PeriodicUniqueness.lean`](Papers/arxiv_2610_09176/PeriodicUniqueness.lean) | `div_reducedPlanarField_nonpos`, `not_isPeriodicODESol_reducedPlanarField`, `eq_inner_or_outer_of_isNonconstPeriodicOrbit`, `lemma_propiedades_dinamicas` |
| `Theorem \ref{main-theorem}`, `Problem \ref{prob:gasull}`, `Remark \ref{rem-nD-vec-field}`, Section 4 | [`Papers/arxiv_2610_09176/MainTheorem.lean`](Papers/arxiv_2610_09176/MainTheorem.lean) | `main_theorem`, `meistersPolynomialPeriodicProblem3D_holds`, `gasullProblem19_holds`, `not_markusYamabeProperty_three`, `hurwitzFamilyFieldND`, `remark_nD_vector_field`, `not_markusYamabeProperty_of_three_le`, `charpoly_fderiv_hurwitzFamilyField_zero`, `reducedPlanarField_nullcline_intersections` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2610_09176'
lake exe axioms --module 'Papers.arxiv_2610_09176'
```
