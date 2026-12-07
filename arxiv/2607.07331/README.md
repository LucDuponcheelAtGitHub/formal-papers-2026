# The Strong Stability of the Perron–Frobenius Semigroup and Almost Global Attractivity (`arXiv:2607.07331v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies in the compiled source `art165.tex` of Pietro
Lorenzetti and George Weiss, *"The strong stability of the Perron-Frobenius semigroup and almost
global attractivity"*, `arXiv:2607.07331v1` (DOI: `10.1016/j.sysconle.2025.106029`), together with
their repairs and compiling genuine-carrier counterexamples under standard Lean axioms.

### 1. Finite-Measure Hypothesis in the $L^1$ Radon–Nikodym Statement (Theorem 2.3, `art165.tex` L397–403)

- **Compiled statement (`art165.tex`, Section 2, Theorem 2.3, L397–403)**:
  Let $(X, \mathcal{A}, m)$ be a $\sigma$-finite measure space. If the measure $\nu$ is absolutely
  continuous with respect to $m$, then there exists a unique $f_\nu \in L^1(X, \mathcal{A}, m)$,
  with $f_\nu \ge 0$, such that $\nu(A) = \int_A f_\nu(x)\,m(\mathrm{d}x)$ for all
  $A \in \mathcal{A}$.
- **Note**:
  In Section 2 (Definition 2.1 and Eq. (2.1), L371–384), $L^1(X, \mathcal{A}, m)$ is defined by
  finiteness of the norm $\|f\|_1 = \int_X |f(x)|\,m(\mathrm{d}x) < \infty$, while measures are not
  restricted to finite measures (Lebesgue measure $\mu$ on $\mathbb{R}^n$ is the standing reference
  measure). Without assuming $\nu(X) < \infty$ (finiteness of $\nu$), the Radon–Nikodym density
  need not belong to $L^1(X, \mathcal{A}, m)$: for $(X, \mathcal{A}, m) = (\mathbb{R},
  \mathcal{B}(\mathbb{R}), \mu)$ with Lebesgue measure $\mu$ and $\nu = \mu$, $(X, \mathcal{A}, m)$
  is $\sigma$-finite and $\nu \ll m$, yet $\frac{\mathrm{d}\nu}{\mathrm{d}m} = 1 \notin
  L^1(\mathbb{R}, \mu)$, and no $f \in L^1(\mathbb{R}, \mu)$ satisfies $\mu(A) = \int_A f\,\mathrm{d}\mu$
  even across Borel sets $A$ of finite measure (compare D. L. Cohn, *Measure Theory*, 2nd ed.,
  Theorem 4.2.2, cited at L395).
- **Impact on downstream results**:
  None. Every application of Theorem 2.3 in the paper (Definition 5.1 and Remark 5.2, L649–671)
  applies Radon–Nikodym to $A \mapsto \int_{\phi_t^{-1}(A)} \rho(x)\,\mathrm{d}x$ for a nonnegative
  density $\rho \in L^1(\Lambda^c)$, which has total mass bounded by $\|\rho\|_{L^1(\Lambda^c)} <
  \infty$ and is therefore a finite measure.
- **Formalized counterexample and repair (`Papers/arxiv_2607_07331/Flow.lean`)**:
  - Counterexample: `Papers.arxiv_2607_07331.radon_nikodym_infinite_measure_counterexample`
  - Amended theorem (adding `[IsFiniteMeasure ν]`): `Papers.arxiv_2607_07331.radon_nikodym_lp1`

### 2. Same-Sign Time Hypothesis in Flow-Preimage Composition (Lemma 3.2, `art165.tex` L475–480)

- **Compiled statement (`art165.tex`, Section 3, Lemma 3.2, L475–480)**:
  For any $A \subseteq \mathbb{R}^n$ and any $t, \tau \in \mathbb{R}$,
  $\phi_{t+\tau}^{-1}(A) = \phi_\tau^{-1}(\phi_t^{-1}(A))$.
- **Note**:
  While the inclusion $\phi_\tau^{-1}(\phi_t^{-1}(A)) \subseteq \phi_{t+\tau}^{-1}(A)$ holds for
  all $t, \tau \in \mathbb{R}$, the reverse inclusion fails for opposite-sign times ($t \tau < 0$)
  when trajectories have finite escape time. In the proof at L485–486, writing
  $\phi_{-(t+\tau)}(y) = \phi_{-\tau}(\phi_{-t}(y))$ for $y \in A \cap D_{-(t+\tau)}$ invokes the
  local group property $\phi_{-\tau}(\phi_{-t}(y)) = \phi_{-t-\tau}(y)$ (L434–435), which requires
  both $-t \in I_y$ and $-t - \tau \in I_y$. When $t \tau \ge 0$, $-t$ lies between $0 \in I_y$ and
  $-(t + \tau) \in I_y$, so order-connectedness of the interval $I_y$ forces $-t \in I_y$; when
  $t \tau < 0$, $-t$ can lie outside $I_y$. Concretely, for the smooth scalar system
  $\dot{x} = x^2$ on $\mathbb{R}^1$ with $y = 1$, the maximal solution $\phi_s(1) = (1 - s)^{-1}$
  has maximal interval $I_1 = (-\infty, 1)$. Taking $t = -2$, $\tau = 2$, and $A = \{1\}$ gives
  $\phi_{-2+2}^{-1}(\{1\}) = \phi_0^{-1}(\{1\}) = \{1\}$, whereas $1 \notin D_2$ implies
  $\phi_{-2}^{-1}(\{1\}) = \phi_2(\{1\} \cap D_2) = \emptyset$ and hence
  $\phi_2^{-1}(\phi_{-2}^{-1}(\{1\})) = \emptyset \neq \{1\}$.
- **Impact on downstream results**:
  None. Lemma 3.2 is invoked in Theorem 5.6(a)(ii) (L801–808) for forward times $t, \tau \ge 0$ and
  implicitly in Remark 5.8 (L895–898) for backward times $t, \tau \le 0$; in both cases
  $t \tau \ge 0$, where exact equality holds unconditionally.
- **Formalized counterexample and repair (`Papers/arxiv_2607_07331/Flow.lean`)**:
  - Counterexample: `Papers.arxiv_2607_07331.flowPreimageSet_opposite_sign_counterexample`
  - Unconditional inclusion: `Papers.arxiv_2607_07331.flowPreimageSet_comp_subset`
  - Repaired same-sign equality ($t \tau \ge 0$):
    `Papers.arxiv_2607_07331.flowPreimageSet_add_eq_of_mul_nonneg`
  - Complete-system full-line equality:
    `Papers.arxiv_2607_07331.flowPreimageSet_add_eq_of_isComplete`

## Source & Attribution

- **Title**: *The strong stability of the Perron-Frobenius semigroup and almost global attractivity*
- **Author(s)**: Pietro Lorenzetti, George Weiss
- **Copyright**: Copyright © 2026 Pietro Lorenzetti, George Weiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07331 (`arXiv:2607.07331v1`); *Systems & Control Letters*, DOI: https://doi.org/10.1016/j.sysconle.2025.106029 (`10.1016/j.sysconle.2025.106029`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems,
corollaries, worked nonlinear examples, and geometric trajectory/trapping-set figures of
`arXiv:2607.07331v1` inside `namespace Papers.arxiv_2607_07331` (exported via
`Papers/arxiv_2607_07331.lean`).

All declarations are proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatized pillars or unproved hypotheses.
Two informal discussion remarks that the authors explicitly present without proof as heuristic or
future-work outlines—the conjectured distributional generator domain $\mathcal{D}(\mathbb{A})$
(`art165.tex` L915–949, *"We think that the generator ... We will not investigate deeper questions
about the generator here, since it is not needed in this paper"*) and the heuristic connection to
Rantzer's density functions (`art165.tex` L1178–1213, *"We only outline the idea, without giving
rigorous arguments"*)—are outside theorem scope. Two minor hypotheses omitted in preliminary source
statements (finiteness of $\nu$ in Theorem 2.3 and same-sign times $t\tau \ge 0$ in Lemma 3.2) are
documented with genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage (`art165.tex`, `arXiv:2607.07331v1`) | Key Declarations (`Papers.arxiv_2607_07331`) |
|:--- |:--- |:--- |
| `Flow.lean` | Sections 2–3: $L^1$ seminorm & quotient, measure absolute continuity, $L^1$ Radon–Nikodym theorem, maximal local ODE flow on $\mathbb{R}^n$, $D_t$, guarded preimages $\phi_t^{-1}(A)$, Remark 3.1, Lemma 3.2, Lemma 3.3 | `l1Norm`, `radon_nikodym_lp1`, `flowInterval`, `flow`, `flowDomainSlice`, `flowPreimageSet`, `IsForwardComplete`, `flowPreimageSet_add_eq_of_mul_nonneg`, `measure_flowPreimageSet_eq_zero` |
| `Defs.lean` | Sections 4 & 6 definitions: invariant sets, extended set distance (`Metric.infEDist`), global and almost global attractors, Remark 4.3 ($\Lambda = \emptyset$, $\Lambda = \mathbb{R}^n$), Lyapunov stability, finite-time almost global attractors, $\Lambda_\varepsilon$, almost forward completeness | `IsInvariantSet`, `ConvergesToSet`, `IsGlobalAttractor`, `IsAlmostGlobalAttractor`, `IsLyapunovStable`, `IsAlmostGlobalAttractorInFiniteTime`, `attractorNeighborhood`, `IsAlmostForwardComplete` |
| `PerronFrobenius.lean` | Section 5: Perron–Frobenius operator $\mathbb{T}_t$ on $L^1(\Lambda^c)$, Radon–Nikodym characterization, explicit Liouville–Jacobian formula (Lemma 5.4), modulus conservation $\mathbb{T}_t|\rho| = |\mathbb{T}_t\rho|$ (Lemma 5.5), positive $C_0$-contraction semigroup (Theorem 5.6), backward semigroup, non-invertibility, and isometric $C_0$-group | `perronFrobeniusOperator`, `perronFrobeniusSemigroupOnCompl`, `perronFrobeniusOperator_explicit`, `perronFrobeniusOperator_abs`, `perronFrobenius_semigroup_properties`, `backwardPerronFrobeniusSemigroup`, `perronFrobeniusGroup_isometry_and_symm` |
| `MainTheorem.lean` | Section 6: closedness & invariance of $\Lambda_\varepsilon$, Proposition 6.2, absorption/escape decomposition ($E_k$, $A_k$, $N_\varepsilon$, $\mathcal{D}_k$), Theorem 6.3, $\dot{x} = -x$ counterexample on $L^1(\{0\}^c)$, Corollary 6.6 | `isAlmostGlobalAttractorInFiniteTime_attractorNeighborhood`, `almost_global_attractivity_or_escape_iff_stronglyStable`, `not_isStronglyStable_perronFrobeniusSemigroup_neg_id_compl_zero`, `isAlmostGlobalAttractor_iff_stronglyStable` |
| `Examples.lean` | Example 1 ($\dot{x} = x^3 - x$: closed-form flow, finite escape time, Jacobian determinant, strong stability on $\Lambda = [-\delta, \delta]$ via Theorem 6.3) and Example 2 ($\dot{x} = -x^3 + x$: Lyapunov-stable $\{-1, 1\}$ vs unstable $\{-1, 0, 1\}$) | `cubicEscapeField`, `flow_cubicEscapeField_of_pos`, `isStronglyStable_cubicEscapeField_image_Icc`, `det_fderiv_flow_neg_cubicEscapeField`, `bistableCubicField`, `isAlmostGlobalAttractor_bistableCubicField_twoPoint`, `not_isLyapunovStable_bistableCubicField_threePoint` |
| `ArtsteinExample.lean` | Example 3 (Artstein's circles on $\mathbb{R}^2$, Figures 1 & 2: circular trajectories, escape ray $\Omega$ of measure zero, almost forward completeness, non-Lyapunov-stable $\{0\}$, explicit heart-shaped $\Lambda_\varepsilon$, strong stability via Corollary 6.6) | `artsteinField`, `artsteinEscapeRay`, `flow_artsteinField_circle_eq`, `isAlmostForwardComplete_artsteinField`, `isAlmostGlobalAttractor_artsteinField_singleton_zero`, `mem_attractorNeighborhood_artsteinField_singleton_zero`, `isStronglyStable_artsteinField_singleton_zero` |

## Reusable Library Additions (`PaperLib/`)

- `PaperLib/Analysis/ODE/MaximalFlow.lean` (`namespace ODE`): maximal local ODE flow slices,
  guarded preimages, escape-time measurability, and nonsingularity on finite-dimensional normed
  spaces.
- `PaperLib/Analysis/Semigroups/PerronFrobenius.lean` (`namespace ODE`): $L^1$ Radon–Nikodym
  transfer operators, explicit Jacobian change-of-variables representation, and positive strongly
  continuous Perron–Frobenius contraction semigroups and isometric groups.
