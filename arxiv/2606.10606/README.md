# Frenet Turns (`arXiv:2606.10606v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boris Shapiro's *Frenet Turns* (`arXiv:2606.10606v1`), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Literal $C^3$ Curve Topology in Dimension Three

#### Source Location
`NumberOfTurnsFF_Checked.tex` (`arXiv:2606.10606v1`), Section 1,
Definition `\label{eq:Wronskian}` and Theorem `\label{thm:Cn-main}` (lines 67–75 and 111–117),
and Section 2 (lines 214–220).

#### Note
In Definition `\label{eq:Wronskian}`, a smooth closed curve $\gamma : S^1 \to \mathbb{R}^n$ is
called *nondegenerate* if its Wronskian determinant
$$\mathcal{W}_\gamma(t) = \det(\gamma'(t), \gamma''(t), \ldots, \gamma^{(n)}(t))$$
vanishes nowhere on $S^1 = \mathbb{R}/2\pi\mathbb{Z}$. Theorem `\label{thm:Cn-main}` then defines
$k(n)$ as the least positive integer $m$ such that the $m$-times traversed planar circle
$$c_m(t) = (\sin mt, \cos mt, 0, \ldots, 0) \in \mathbb{R}^n$$
admits arbitrarily small nondegenerate perturbations in the literal $C^n$ topology, and states
$$k(2) = 1, \qquad k(3) = 2, \qquad k(n) = 1 \quad (n \ge 4).$$

While $k(2) = 1$ and $k(n) = 1$ ($n \ge 4$) hold verbatim in the literal $C^n$ topology
(`thm_Cn_main_two` and `thm_Cn_main_ge_four` in [CnPerturbations.lean](Papers/arxiv_2606_10606/CnPerturbations.lean)),
the literal $C^3$-topology statement $k(3) = 2$ does not hold: for **every** integer $m \ge 1$, no
$2\pi$-periodic $C^3$ curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ satisfying
$\|\gamma^{(k)}(t) - c_m^{(k)}(t)\| < \frac{1}{100}$ for $k \in \{0, 1, 2\}$ and all $t$ can have
nowhere-vanishing Wronskian $\mathcal{W}_\gamma(t)$.

**Mathematical reason.** Set $v(t) = \gamma'(t) \times \gamma''(t)$. For $c_m$, one has
$v_{c_m,3}(t) = -m^3$ and $c_{m,1}(t) c_{m,2}'(t) - c_{m,2}(t) c_{m,1}'(t) = -m$. Any $C^2$
perturbation within $\delta = \frac{1}{100}$ of $c_m$ satisfies $v_3(t) < 0$ and
$A(t) := \gamma_1(t)\gamma_2'(t) - \gamma_2(t)\gamma_1'(t) < 0$ for all $t \in \mathbb{R}$. Hence
$(\gamma_1', \gamma_2')$ is nowhere zero and $\gamma_3'(t) = \beta_1(t)\gamma_1'(t) + \beta_2(t)\gamma_2'(t)$
with $2\pi$-periodic $C^1$ coefficients $\beta_1 = -v_1/v_3$ and $\beta_2 = -v_2/v_3$. Differentiating
yields $\beta_1'\gamma_1' + \beta_2'\gamma_2' = 0$, so $(\beta_1', \beta_2') = (-\mu\gamma_2', \mu\gamma_1')$
for a continuous function $\mu$, and expanding the $3 \times 3$ Wronskian gives
$$\mathcal{W}_\gamma(t) = \mu(t)\,v_3(t)^2.$$
If $\mathcal{W}_\gamma(t) \neq 0$ everywhere, connectedness forces $\mu(t)$ to have constant strict
sign on $\mathbb{R}$. Yet
$$\frac{d}{dt}\big(\gamma_3(t) - \beta_1(t)\gamma_1(t) - \beta_2(t)\gamma_2(t)\big) = -\mu(t)\,A(t)$$
also has constant strict sign, so its integral over $[0, 2\pi]$ is nonzero, contradicting the
$2\pi$-periodicity of $\gamma_3 - \beta_1\gamma_1 - \beta_2\gamma_2$. Thus
$\{m \ge 1 : \text{AdmitsSmallCnNondegenPerturb } 3\, m\} = \emptyset$ and
`minPerturbTurns 3 = 0`.

#### Lean Counterexample and Amended Statements
In [ThreeDimPerturbations.lean](Papers/arxiv_2606_10606/ThreeDimPerturbations.lean):
- `no_c2_close_nondegen_three`: proves that for every $m \ge 1$ and every $2\pi$-periodic
  nondegenerate $C^3$ curve $\gamma : \mathbb{R} \to \mathbb{R}^3$, there exist $k \le 2$ and
  $t \in \mathbb{R}$ with $\|\gamma^{(k)}(t) - c_m^{(k)}(t)\| \ge \frac{1}{100}$.
- `not_admitsSmallCnNondegenPerturb_three` and `minPerturbTurns_three_eq_zero`: prove
  `¬ AdmitsSmallCnNondegenPerturb 3 m` for all $m \ge 1$ and `minPerturbTurns 3 = 0`.
- `thm_Cn_main_three_counterexample`: refutes `AdmitsSmallCnNondegenPerturb 3 2 ∧ minPerturbTurns 3 = 2`.
- `c1_one_turn_perturbation_three`: proves that if $C^3$ closeness is relaxed to $C^1$ closeness,
  then even the once-covered circle $c_1$ admits arbitrarily $C^1$-small smooth closed
  nondegenerate perturbations in $\mathbb{R}^3$.
- `regular_homotopy_two_turn_three`: proves the classical Fenchel–Milnor theorem under regular
  homotopy preserving local convexity ($\gamma' \times \gamma'' \neq 0$), constructing an explicit
  smooth homotopy `twoTurnHomotopy3D` starting at $c_2$ through closed locally convex space curves
  to a closed nondegenerate curve in $\mathbb{R}^3$.

## Source & Attribution

- **Title**: *Frenet turns*
- **Author(s)**: Boris Shapiro
- **Copyright**: Copyright © 2026 Boris Shapiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10606 (`arXiv:2606.10606v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Formalization Scope

Boris Shapiro investigates A. Agrachev's question on how many times a planar circle
$$c_m(t) = (\sin mt, \cos mt, 0, \ldots, 0) \in \mathbb{R}^n$$
must be traversed to admit nondegenerate spatial deformations, showing that three distinct
interpretations yield sharply different answers:

1. **Literal $C^n$ curve topology (`CnPerturbations.lean`, `ThreeDimPerturbations.lean`)**:
   - In dimension $n = 2$ and in every dimension $n \ge 4$, the once-covered circle $c_1$ admits
     arbitrarily $C^n$-small closed nondegenerate perturbations ($\det(\gamma', \ldots, \gamma^{(n)}) \neq 0$
     everywhere), giving $k(2) = 1$ (`thm_Cn_main_two`) and $k(n) = 1$ for all $n \ge 4$
     (`prop_Cn_lift`, `thm_Cn_main_ge_four`) via an inductive smooth zero-first-harmonic curve
     construction (`exists_auxiliary_curve`) and periodic inversion of $D^2 + 1$ (`liftODEPrimitive`).
   - In dimension $n = 3$, under the literal $C^3$ curve topology and Wronskian nondegeneracy, no
     $m$-times covered circle $c_m$ ($m \ge 1$) admits a closed nondegenerate perturbation within
     $1/100$ in $C^2$ (`no_c2_close_nondegen_three`, `minPerturbTurns_three_eq_zero`; see
     `## Formalization Notes`). Two standard valid three-dimensional statements hold instead and are
     proved in `ThreeDimPerturbations.lean`:
     - Under $C^1$ closeness, even the once-covered circle $c_1$ admits arbitrarily $C^1$-small
       smooth closed nondegenerate perturbations (`c1_one_turn_perturbation_three`).
     - Under regular homotopy preserving local convexity ($\gamma' \times \gamma'' \neq 0$), the
       twice-covered circle $c_2$ deforms smoothly through closed locally convex space curves to a
       closed nondegenerate curve (`regular_homotopy_two_turn_three`).

2. **Fixed-normal-frame Frenet control obstruction (`FrenetSystem.lean`, `ControlObstruction.lean`)**:
   - Even in $\mathbb{R}^4$, the helical family
     $\gamma_\varepsilon(t) = (\cos t, \sin t, \varepsilon\cos 2t, \varepsilon\sin 2t)$ has
     $\mathcal{W}_{\gamma_\varepsilon} \equiv 72\varepsilon^2$ and converges to $c_1$ in $C^\infty$,
     yet its Frenet curvatures satisfy $(\kappa_1, \kappa_2, \kappa_3) \to (1, 0, 2)$
     (`dimFourWarningCurve`, `tendsto_dimFourWarningCurvature₁/₂/₃`).
   - By the spherical Fenchel theorem (`spherical_fenchel_obstruction`), every closed positive
     Frenet frame in $\mathbb{R}^n$ ($n \ge 4$) satisfies
     $$\int_0^T \sqrt{u_{n-2}(t)^2 + u_{n-1}(t)^2}\,dt \ge 2\pi$$
     (`strong_control_obstruction`), ruling out any $L^1$ approach to a fixed normally framed
     planar curve (`not_tendsto_last_two_controls_eLpNorm`).

3. **Decorated turn vectors & constant-control openings (`ConstantControls.lean`, `DecoratedOpenings.lean`)**:
   - In $\mathbb{R}^4$, every nonresonant positive pair $(p, q)$ ($p \neq q$) is strongly
     accessible by positive constant controls $(a_\varepsilon, \varepsilon, c_\varepsilon)$
     (`thm_constant_control_opening`, `isStronglyAccessible4D_of_ne`), with $(1, 2)$ as the
     minimal one-tangent-turn model (`cor_first_one_turn`) and $(p, 0)$ inaccessible
     (`not_isStronglyAccessible4D_zero`), while $(p, p)$ splits eigenvalues (`rem_resonance_4d`).
   - In even dimension $n = 2r$, every vector $\mathbf{p} = (p_1, \ldots, p_r) \in \mathbb{Z}_{>0}^r$
     with pairwise distinct entries is strongly accessible by positive constant controls via the
     implicit function theorem (`thm_even_constant_openings`, `isStronglyAccessibleEven_of_pairwise_ne`),
     yielding $(1, 2, \ldots, r)$ (`cor_even_one_turn`). In odd dimensions $n = 2r + 1$, constant
     positive controls with closed frame always have nonzero base-curve drift
     (`prop_odd_constant_obstruction`).

4. **Frenet frame length bounds (`DecoratedOpenings.lean`)**:
   - Every closed positive Frenet trajectory in $\mathbb{R}^4$ satisfies $L_F(\gamma) \ge 2\pi\sqrt{2}$
     (`universal_frameLength_lower_bound_4d`), while decorated constant-control openings achieve
     infimum upper bounds $2\pi\sqrt{p^2 + q^2}$ (`sInf_frameLength_openings4D_le`),
     $2\pi\sqrt{5}$ for $(1, 2)$ (`sInf_frameLength_first_one_turn_le`), and
     $2\pi\sqrt{r(r+1)(2r+1)/6}$ for $(1, 2, \ldots, r)$ in $\mathbb{R}^{2r}$
     (`sInf_frameLength_even_one_turn_le`).

## Module Map

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2606_10606.lean](Papers/arxiv_2606_10606/) | Umbrella export | Exports all six submodules |
| [CnPerturbations.lean](Papers/arxiv_2606_10606/CnPerturbations.lean) | Sections 1–2 | `wronskian`, `IsNondegenerateCurve`, `coveredCircle`, `minPerturbTurns`, `exists_auxiliary_curve`, `prop_Cn_lift`, `thm_Cn_main_two`, `thm_Cn_main_ge_four` |
| [ThreeDimPerturbations.lean](Papers/arxiv_2606_10606/ThreeDimPerturbations.lean) | Sections 1–2 (`n = 3`) | `crossProduct3D`, `IsLocallyConvex3D`, `no_c2_close_nondegen_three`, `minPerturbTurns_three_eq_zero`, `c1_one_turn_perturbation_three`, `regular_homotopy_two_turn_three` |
| [FrenetSystem.lean](Papers/arxiv_2606_10606/FrenetSystem.lean) | Sections 1 & 3 | `frenetMatrix`, `frenetFrame`, `IsPositiveControl`, `frenetBaseCurve`, `IsClosedFrenetTrajectory`, `frameLength`, `dimFourWarningCurve` |
| [ConstantControls.lean](Papers/arxiv_2606_10606/ConstantControls.lean) | Sections 4–5 | `constFrenetMatrix`, `interlaceControls`, `exists_four_dim_constant_opening`, `rem_resonance_four_dim`, `even_constant_openings`, `odd_constant_control_obstruction` |
| [ControlObstruction.lean](Papers/arxiv_2606_10606/ControlObstruction.lean) | Section 3 | `SphericalPoint`, `sphericalLength`, `spherical_fenchel_obstruction`, `strong_control_obstruction`, `not_tendsto_last_two_controls_eLpNorm`, `isClosedFrenetTrajectory_const_two_three_two` |
| [DecoratedOpenings.lean](Papers/arxiv_2606_10606/DecoratedOpenings.lean) | Sections 4–6 | `IsStronglyAccessible4D`, `thm_constant_control_opening`, `cor_first_one_turn`, `thm_even_constant_openings`, `prop_odd_constant_obstruction`, `universal_frameLength_lower_bound_4d`, `sInf_frameLength_openings4D_le`, `sInf_frameLength_even_one_turn_le` |
