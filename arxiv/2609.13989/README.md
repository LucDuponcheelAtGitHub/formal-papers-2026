# Lean 4 Formalization of `arXiv:2609.13989`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Rahul Barthwal and Lilu Sahu (2026),
*Well-posedness for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
approximation*, `arXiv:2609.13989v2` (`2026-10-07`).

**Truthful Scope (Partial Formalization with Counterexamples under Standard Lean Axioms):**
Every theorem, lemma, definition, and counterexample in this formalization is verified strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero custom axioms. All sound compiled definitions, eigenstructure and decoupling theorems,
scalar parabolic maximum principles, power-entropy viscous gradient estimates, `L¹_loc`
precompactness, 1D viscous shock profile existence/uniqueness, and the Kang–Vasseur weighted
Poincaré inequality are proved in full. However, several key compiled claims in `arXiv:2609.13989v2`
(`Proposition 3.2`, `Theorem 4.3`, and `Assumption 5.1`, along with structural conditions inside
`Lemma 5.5` and `Theorem 5.2`) do not hold as stated under the paper's assumptions; we formalize
concrete `0`-`sorry` counterexample disproofs for those claims under standard Lean axioms and omit
the strictly dependent downstream stability theorems (`Lemma 5.5` and `Theorem 5.2`).

## Source & Attribution

- **Title**: *Well-posedness for a class of $n\times n$ hyperbolic systems and shock stability for the viscous approximation*
- **Author(s)**: Rahul Barthwal, Lilu Sahu
- **Copyright**: Copyright © 2026 Rahul Barthwal, Lilu Sahu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13989v2 (`arXiv:2609.13989v2`); arXiv math.AP (2026), publication date 2026-10-07
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Source Correspondence

| Module | Paper Section / Labels (`main.tex`) | Key Declarations (`Papers.arxiv_2609_13989.*`) |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2609_13989/Defs.lean) | §1 Assumption 1.1 (`assumption_state_space`, L516–537), `(1.3)–(1.5)` (L539–550), Def 1.2 (`weak_soln`, L680–690), §3 `(3.1)–(3.4)` (L944–998) | `coneC`, `stateSpaceU`, `radialProfileV`, `IsAdmissibleVelocity`, `reconstructState`, `euler_homogeneity`, `exists_admissibleVelocity_witness`, `omegaT`, `MemBVLoc`, `IsWeakSolution`, `IsViscousCauchySol`, `IsScalarVelocitySol`, `IsRatioTransportSol` |
| [Eigenstructure.lean](Papers/arxiv_2609_13989/Eigenstructure.lean) | §2 (`sec: hyperbolicity`, L762–941), Lemma 2.1 (`lem:eigenstructure_homogeneous_system`, L804–921), characteristic fields & Riemann invariants (L922–940) | `fluxFn`, `fluxJacobian`, `directionalFluxJacobian`, `lambdaLD`, `lambdaGN`, `eigVecTangential`, `eigVecBasis`, `isDiagonalizable_fluxJacobian`, `isDiagonalizable_directionalFluxJacobian`, `linearDegeneracy_dirLambdaLD`, `genuineNonlinearity_dirLambdaGN`, `gradient_ratioVec_inner_self`, `riemannInvariants_orthogonal` |
| [ViscousDecoupling.lean](Papers/arxiv_2609_13989/ViscousDecoupling.lean) | §3 Lemma 3.1 (`lem:decoupled_system`, L971–1126), reconstruction via `(1.4)` (L1445–1474), refutation of Prop 3.2 (`lem:global_viscous`, L1128–1170) | `viscous_pde_iff_expanded`, `scalar_pde_of_expanded`, `ratio_pde_of_expanded`, `lemma_3_1_decoupled_system`, `invariantDomain`, `viscous_pde_of_decoupled_pdes`, `isAdmissibleVelocity_counter`, `counterInit`, `viscous_firstCoord_deriv_zero_eq_neg_half`, `viscous_exits_of_pde_at_zero`, `not_exists_viscousCauchySol_counterInit` |
| [VelocityEstimate.lean](Papers/arxiv_2609_13989/VelocityEstimate.lean) | §3 Prop 3.2 scalar invariant interval (L1152–1322), §4 Lemma 4.2 (`lem:power_entropy_V`, L1854–2040) | `Vsol_mem_Icc_of_isScalarVelocitySol`, `powerEntropy`, `powerEntropyFlux`, `powerEntropy_identity`, `local_viscous_gradient_estimate`, `local_viscous_gradient_estimate_uniform` |
| [CompactnessHelpers.lean](Papers/arxiv_2609_13989/CompactnessHelpers.lean) | §4 Lemma 4.1 helpers (`(4.4)–(4.5)`, Stampacchia sign regularization, weight `\vartheta`) | `smoothSign`, `smoothAbs`, `intervalIntegral_sign_mul_deriv_eq`, `vartheta`, `abs_coordPartial_vartheta_le`, `abs_laplacian_vartheta_le`, `integrable_vartheta`, `B_scalar`, `F_scalar`, `W_pde_identity` |
| [VarthetaContraction.lean](Papers/arxiv_2609_13989/VarthetaContraction.lean) | §4 Lemma 4.1 Carrillo–Kruzhkov `L^1(\vartheta)` contraction `(4.11)` (L1503–1670) | `vartheta_translation_bound` |
| [Compactness.lean](Papers/arxiv_2609_13989/Compactness.lean) | §4 Lemma 4.1 (`lemma: L1_compact`, L1481–1852) | `local_spatial_translation_bound`, `time_translation_bound`, `lemma_4_1_L1_loc_precompact_of_bounded`, `lemma_4_1_L1_loc_precompact` |
| [WeakCounterexample.lean](Papers/arxiv_2609_13989/WeakCounterexample.lean) | §4 Theorem 4.3 (`main_theorem_1`, L2043–2059), §5 Assumption 5.1 (`assumption2`, L2156–2158), Lemma 5.5 `(5.27)` (L2488–2491), Theorem 5.2 (`main_theorem_2`, L2151, L2164) | `isAdmissibleVelocity_counterexample`, `m0_lt_M0_of_box_subset`, `not_assumption2_of_farField`, `not_assumption2_of_farField_torus`, `R2_pos_of_m0_lt_M0`, `not_forall_delta_eq_sub`, `farField_linearDegeneracy_forces_gamma_one`, `isWeakSolution_counterWeakSol₁`, `isWeakSolution_counterWeakSol₂`, `not_ae_eq_counterWeakSol₂_counterWeakSol₁`, `theorem_4_3_nonuniqueness_counterexample` |
| [ViscousShock.lean](Papers/arxiv_2609_13989/ViscousShock.lean) | §5.1 `(5.3)` (L2149–2153), Lemma 5.3 (`lem:existenceofviscouswave`, L2178–2187), Lemma 5.4 (`eq: poincare_type_inequality`, Kang–Vasseur Lemma 2.9, L2192–2197) | `fluxF1`, `viscosityB`, `shockSpeedRH`, `shockPhase`, `viscousWaveProfile`, `strictAnti_viscousWaveProfile`, `contDiff_viscousWaveProfile`, `viscousWaveProfile_ode_first`, `viscousWaveProfile_ode_second`, `tendsto_viscousWaveProfile_atBot`, `tendsto_viscousWaveProfile_atTop`, `viscousWaveProfile_unique_up_to_shift`, `reconstructState_viscousWaveProfile_mem_stateSpaceU`, `weighted_poincare_zero_one`, `weighted_poincare_zero_one_of_contDiffOn_Icc`, `weighted_poincare_zero_one_sharp` |

Top-level umbrella module: [Papers/arxiv_2609_13989.lean](Papers/arxiv_2609_13989/).

## Verification

To build and verify axioms strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

```bash
lake build
lake exe axioms --module Papers.arxiv_2609_13989
```

## Formalization Notes

Formalization target: Rahul Barthwal and Lilu Sahu (2026), *Well-posedness for a class of
$n\times n$ hyperbolic systems and shock stability for the viscous approximation*,
`arXiv:2609.13989v2` (<https://arxiv.org/abs/2609.13989v2>).

Every discrepancy documented below is accompanied by a machine-checked, `0`-`sorry` Lean 4
counterexample or unsatisfiability theorem proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with explicit standing-hypothesis non-vacuity
witnesses (`Papers.arxiv_2609_13989.exists_admissibleVelocity_witness`,
`Papers.arxiv_2609_13989.isAdmissibleVelocity_counter`, and
`Papers.arxiv_2609_13989.isAdmissibleVelocity_counterexample`).

---

### 1. Proposition 3.2 (`lem:global_viscous`, `main.tex:1128-1170`)

### Statement discrepancy

Proposition 3.2 asserts that for any $\epsilon > 0$, $T > 0$, $\alpha \in (0, 1)$, and
$\mathbf{U}_0^\epsilon \in C_b^{2+\alpha}(\mathbb{R}^d; \mathcal{U})$ taking values in a box
$[m, M]^n \subset \mathcal{U}$ ($0 < m < M$), the viscous Cauchy problem `(3.1)-(3.2)` admits a
unique classical solution $\mathbf{U}^\epsilon \in C([0,T]; C_b^{1+\alpha}(\mathbb{R}^d; \mathcal{U})) \cap C^1([0,T]; C_b^\alpha(\mathbb{R}^d; \mathcal{U}))$, and that
$\mathcal{I} = \{\mathbf{U} \in \mathcal{U} : m_0 \le V(\mathbf{U}) \le M_0,\, m/M \le \theta_i \le M/m\}$
is an invariant domain.

Under Assumption 1.1 (`assumption_state_space`), this invariance claim does not hold in general.
In the proof (`main.tex:1394-1443`), $V^\epsilon \in [m_0, M_0]$ and $\theta_i^\epsilon \in [m/M, M/m]$
only imply $u_1^\epsilon = (V^\epsilon / g(\boldsymbol\theta^\epsilon))^{1/k} \ge (m_0 / \nu_+)^{1/k}$,
which can be strictly smaller than $c$. Concretely, take $n = 2$, $d = 1$, $k = 1$, $c = 1$,
$m = 1$, $M = 2$, $\mathcal{G} = (0, 3)$, $\mathcal{K} = [1/2, 2]$, $V(u_1, u_2) = u_2$, and
initial datum $\mathbf{U}_0(x) = (1, \tfrac{3}{2} + \tfrac{1}{2}\tanh x) \in C_b^{2+1/2}(\mathbb{R}; [1,2]^2)$.
At $x = 0, t = 0$, $u_1(x, 0) \equiv 1$ has $\partial_x u_1 = 0$ and $\partial_{xx} u_1 = 0$, while
$\partial_x V(\mathbf{U}_0)(0) = 1/2$, so `(3.1)` forces $\partial_t u_1(0, 0) = -1/2 < 0$. Hence any
classical solution immediately drops below $u_1 = 1 = c$ and exits both $\mathcal{U}$ and
$\mathcal{I}$ at some $t \in (0, T]$. Additionally, `Papers.arxiv_2609_13989.m0_lt_M0_of_box_subset`
shows $0 < m_0 < M_0$ in `(3.9)`.

### Lean counterexample and retained sound portion

- Standing-hypothesis witness and datum properties (`ViscousDecoupling.lean`):
  - `Papers.arxiv_2609_13989.isAdmissibleVelocity_counter`
  - `Papers.arxiv_2609_13989.box_subset_stateSpaceU_counter`
  - `Papers.arxiv_2609_13989.counterInit_mem_box_and_stateSpaceU`
- Disproof theorems (`ViscousDecoupling.lean`):
  - `Papers.arxiv_2609_13989.viscous_firstCoord_deriv_zero_eq_neg_half`
  - `Papers.arxiv_2609_13989.viscous_exits_of_pde_at_zero`
  - `Papers.arxiv_2609_13989.not_exists_viscousCauchySol_counterInit`
- Retained sound portion: the scalar parabolic maximum principle `V^\epsilon(x, t) \in [m_0, M_0]`
  for bounded classical solutions of `(3.3)` is proved unconditionally in
  `Papers.arxiv_2609_13989.Vsol_mem_Icc_of_isScalarVelocitySol` (`VelocityEstimate.lean`).
- Downstream results not formalized (depend on `lem:global_viscous`):
  `Lemma 5.5` (`lem:forW`, `main.tex:2223-2498`) and `Theorem 5.2` (`main_theorem_2`,
  `main.tex:2161-2174`), together with the viscous-existence step in `Theorem 4.3` invoking
  `lem:global_viscous` for arbitrary $BV_{\mathrm{loc}}$ data; `Lemma 4.1` (`lemma: L1_compact`)
  and `Lemma 4.2` (`lem:power_entropy_V`) are proved unconditionally under explicit
  classical-solution hypotheses on `V^\epsilon`.

---

### 2. Theorem 4.3 (`main_theorem_1`, `main.tex:2043-2059`)

### Statement discrepancy

Theorem 4.3 asserts that for $\mathbf{U}_0 \in L^\infty(\mathbb{R}^d; \mathbb{R}^n) \cap BV_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^n)$
with $\mathbf{U}_0 \in [m, M]^n \subset \mathcal{U}$ and $\int_{\mathbb{R}^d} |\nabla V_0(x)|\,dx \le \Lambda_0$,
the vanishing-viscosity limit $\mathbf{U}$ is the **unique** weak solution of the inviscid
Cauchy problem `(1.1)-(1.2)` in the sense of Definition 1.2 (`weak_soln`, `main.tex:680-690`).

Definition 1.2 requires only $\mathbf{U} \in L^\infty(\Omega_T; \mathcal{U}) \cap BV_{\mathrm{loc}}(\Omega_T; \mathcal{U})$
and the distributional weak formulation, with no entropy condition. Consequently, weak solutions
are not unique even for constant smooth initial data $\mathbf{U}_0(x) \equiv (2, 2)^\top$. With
$n = 2$, $d = 1$, $k = 1$, $c = 1/2$, $\mathcal{G} = (0, 5)$, $\mathcal{K} = [1/4, 4]$, and
$V(u_1, u_2) = u_1$, we have $[1, 3]^2 \subset \mathcal{U}$ and $\int_{\mathbb{R}} |\nabla V_0| = 0 \le 1$:
- the constant viscous family $\mathbf{U}^\epsilon \equiv (2, 2)^\top$ satisfies `(3.1)-(3.2)` for all
  $\epsilon > 0$ and converges to the weak solution $\mathbf{U}_1 \equiv (2, 2)^\top$;
- the piecewise-constant four-sector function
  $$
  \mathbf{U}_2(x, t) = \begin{cases}
  (2, 2)^\top, & x < 3t,\\
  (1, 1)^\top, & 3t \le x < 4t,\\
  (3, 3)^\top, & 4t \le x < 5t,\\
  (2, 2)^\top, & x \ge 5t
  \end{cases}
  $$
  takes values in $[1, 3]^2 \subset \mathcal{U}$, belongs to $L^\infty(\Omega_T) \cap BV_{\mathrm{loc}}(\Omega_T)$,
  satisfies the exact Rankine–Hugoniot jump relations $(3 = \frac{4-1}{2-1}$, $4 = \frac{9-1}{3-1}$,
  $5 = \frac{9-4}{3-2})$ with initial trace $(2, 2)^\top$, and hence is a second weak solution
  in the sense of Definition 1.2 that differs from $\mathbf{U}_1$ on the nonempty open wedge
  $\{(x, t) \in \Omega_T : 3t < x < 4t\}$.

(In addition, the theorem assumes an approximating sequence of smooth viscous solutions
$\mathbf{U}^\epsilon$ whose global existence for general $BV_{\mathrm{loc}}$ data relies on
Proposition 3.2.)

### Lean counterexample

- Standing witness (`WeakCounterexample.lean`):
  `Papers.arxiv_2609_13989.isAdmissibleVelocity_counterexample`,
  `Papers.arxiv_2609_13989.mem_stateSpaceU_counterexample_of_Icc`.
- Disproof theorem (`WeakCounterexample.lean`):
  `Papers.arxiv_2609_13989.theorem_4_3_nonuniqueness_counterexample`, built from
  `Papers.arxiv_2609_13989.isViscousCauchySol_const_diagTwo`,
  `Papers.arxiv_2609_13989.isWeakSolution_counterWeakSol₁`,
  `Papers.arxiv_2609_13989.isWeakSolution_counterWeakSol₂`, and
  `Papers.arxiv_2609_13989.not_ae_eq_counterWeakSol₂_counterWeakSol₁`.
- Downstream results not formalized (depend on `main_theorem_1`): none (`Section 6`,
  `sec: conclusions` at `main.tex:2530`, contains only summary outlook prose).

---

### 3. Assumption 5.1 (`assumption2`, `main.tex:2156-2158`), Lemma 5.5 (`lem:forW`, `main.tex:2223-2498`), and Theorem 5.2 (`main_theorem_2`, `main.tex:2151, 2161-2174`)

### Statement discrepancies

1. **Unsatisfiability of $M_0 \|(W^\epsilon)^{k+1}\|_{L^\infty} \le m_0 W_-^{k+1}$ (`assumption2`, `main.tex:2157`) and positivity of $R_2$ in `(5.27)` (`main.tex:2488-2491`):**
   Whenever $0 < m < M$ and $[m, M]^n \subset \mathcal{U}$, positive homogeneity of $V$ forces
   $0 < m_0 < M_0$ in `(3.9)` (`main.tex:1153`). Meanwhile, any continuous function $W_0$ with
   far-field limit $W_0(x) \to W_- > 0$ as $x_1 \to -\infty$ satisfies $\|W_0^{k+1}\|_{L^\infty} \ge W_-^{k+1}$
   (and likewise $\|f_1''(W_0)\|_{L^\infty} \ge f_1''(W_-)$). Consequently,
   $$
   M_0 \|(W_0)^{k+1}\|_{L^\infty} > m_0 W_-^{k+1}
   \qquad\text{and}\qquad
   M_0 \|f_1''(W_0)\|_{L^\infty} > m_0 f_1''(W_-)
   $$
   on both $\mathbb{R}^d$ and the cylinder $\Omega_s = \mathbb{R} \times \mathbb{T}^{d-1}$. In the
   proof of Lemma 5.5, this forces the constant term $\frac{1}{2}(\|f_1''\|_{L^\infty} - \frac{m_0}{M_0} f_1''(W_-))$
   in `(5.27)` (`main.tex:2490`) to be strictly positive, so $R_2 > 0$ for every $\delta > 0$.
2. **Contradictory universal quantifier on $\delta'$ (`assumption2`, `main.tex:2157`):**
   Assumption 5.1 writes *"assume that for any $\delta' \in (0, 1)$, the far field states $W_\pm$,
   defined in `(5.2)`, satisfy $W_+ = W_- - \delta'$"*. Since $W_+$ and $W_-$ are fixed constants,
   no pair $(W_-, W_+)$ can satisfy $W_+ = W_- - \delta'$ for every $\delta' \in (0, 1)$.
3. **Collapse of $\gamma_i$ in Theorem 5.2 (`main_theorem_2`, `main.tex:2151, 2164`):**
   Combining `(5.3)`, which sets $u_{i\pm} = \gamma_i u_{1\pm}$ for $i = 2, \dots, n$, with the
   hypothesis $u_{i+} = u_{i-} - \delta$ for all $i = 1, \dots, n$ ($\delta > 0$) in Theorem 5.2
   yields $\gamma_i (u_{1-} - \delta) = \gamma_i u_{1+} = u_{i+} = u_{i-} - \delta = \gamma_i u_{1-} - \delta$,
   forcing $(\gamma_i - 1)\delta = 0$, i.e., $\gamma_i = 1$ for every $i \ge 2$.

### Lean counterexamples and omitted downstream results

- Disproof theorems (`WeakCounterexample.lean`):
  - `Papers.arxiv_2609_13989.m0_lt_M0_of_box_subset`
  - `Papers.arxiv_2609_13989.not_assumption2_of_farField`
  - `Papers.arxiv_2609_13989.not_assumption2_of_farField_torus`
  - `Papers.arxiv_2609_13989.R2_pos_of_m0_lt_M0`
  - `Papers.arxiv_2609_13989.not_forall_delta_eq_sub`
  - `Papers.arxiv_2609_13989.farField_linearDegeneracy_forces_gamma_one`
- Omitted downstream claims: `Lemma 5.5` (`lem:forW`, `main.tex:2223-2498`), `Theorem 5.2`
  (`main_theorem_2`, `main.tex:2161-2174`), and the decay/stability portion of `Remark 5.6`
  (`rem:forviscousshock`, `main.tex:2499-2501`) referencing `lem:forW` depend strictly on the
  unsatisfiable `Assumption 5.1` and `Proposition 3.2`, and are therefore omitted from the
  formalization without conditional wrappers. Meanwhile, the self-contained 1D viscous shock
  profile theorem (`Lemma 5.3`, `lem:existenceofviscouswave`, `main.tex:2178-2187`) and the
  Kang–Vasseur weighted Poincaré inequality (`Lemma 5.4`, `eq: poincare_type_inequality`, citing
  `[MR4195742]` Lemma 2.9, `main.tex:2192-2197`) are proved in full in `ViscousShock.lean`.
