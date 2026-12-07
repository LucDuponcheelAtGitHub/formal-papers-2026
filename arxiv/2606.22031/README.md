# Prescribed–Energy Connecting Orbits for Quasilinear Conservative Systems (`arXiv:2606.22031`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Renan J. S. Isneri** and **Piero Montecchiari**, *"Prescribed–energy connecting orbits for quasilinear conservative systems"*, `arXiv:2606.22031` (`arXiv:2606.22031v1`), *Journal of Differential Equations* (2026), DOI: https://doi.org/10.1016/j.jde.2026.114667.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing **Renan J. S. Isneri** and **Piero Montecchiari**, *"Prescribed–energy connecting orbits for quasilinear conservative systems"*, `arXiv:2606.22031` (`arXiv:2606.22031v1`, `Piero-Renan_2026_.tex`).

### 1. Remark 3.20 (`Piero-Renan_2026_.tex`, lines 2284–2299): Uniqueness of Global Continuation Across Contact Times

- **Compiled statement**: Under the paper's standing hypothesis $V \in C^1(\mathbb{R}^N; \mathbb{R})$ and profile conditions $(\phi_1)$–$(\phi_2)$, Remark 3.20 notes that if $\phi : [0, +\infty) \to (0, +\infty)$ is $C^1$ with $\phi(0) > 0$, then $g(\xi) = \phi(|\xi|)\xi$ is $C^1$ at $\xi = 0$ with $Dg(0) = \phi(0)I$, so the solutions $q_c$ are global $C^2$ solutions of $(\phi(|\dot{q}|)\dot{q})' = \nabla V(q)$ on $\mathbb{R}$, and concludes (lines 2297–2299):
  > *"Moreover, the continuation across the contact times is unique, so $q_c$ is the unique global extension of the given $c$--connection."*

- **Discussion**:
  1. **Global $C^2$ regularity holds unconditionally as stated**: When $\phi \in C^1([0, +\infty))$ satisfies $(\phi_1)$–$(\phi_2)$ with $\phi(0) > 0$ and $V \in C^1$, the inverse momentum map $g^{-1}$ is globally $C^1$ (`IsQuasilinearProfile.contDiff_momentumInv_of_contDiffOn_Ici`), and every global $C^1$ weak solution—in particular `entireConnectingOrbit α ω q`—is globally $C^2$ on $\mathbb{R}$ and satisfies $(\phi(|\dot{q}|)\dot{q})' = \nabla V(q)$ classically at every $t \in \mathbb{R}$ (`contDiff_two_of_isWeakEulerLagrangeOn_top` and `IsCConnection.entireConnectingOrbit_contDiff_two` in `Papers/arxiv_2606_22031/GlobalRegularity.lean`).
  2. **Unique continuation across contact times requires local Lipschitz regularity of $\nabla V$**: Writing the second-order system in Hamiltonian form $\dot{q} = g^{-1}(p)$, $\dot{p} = \nabla V(q)$, the map $p \mapsto g^{-1}(p)$ is $C^1$ (hence locally Lipschitz) when $\phi \in C^1([0, +\infty))$ and $\phi(0) > 0$, whereas $q \mapsto \nabla V(q)$ is only continuous when $V$ is merely $C^1$. If a finite contact time occurs at a critical point $x_0 \in \{V = c\}$ with $\nabla V(x_0) = 0$ (for example at $c = 0$ in a $C^1$ double-well potential), the equilibrium $(x_0, 0)$ can exhibit Peano-type non-uniqueness even in the semilinear case $\phi \equiv 1$, allowing a minimal $0$-connection reaching $x_0$ in finite time with zero velocity to be continued either by time reflection (`entireConnectingOrbit`) or by remaining stationary at $x_0$.

- **Counterexample under $V \in C^1$**: `Papers.arxiv_2606_22031.nonunique_extension_contDiff_one_witness` (`Papers/arxiv_2606_22031/GlobalRegularity.lean`) constructs on `EuclideanSpace ℝ (Fin 1)` with $\phi \equiv 1$ (`IsQuasilinearProfile ϕ 2 2`, $\phi \in C^1([0, +\infty))$, $\phi(0) = 1 > 0$) and the $C^1$ double-well potential
  $$V(x) = 8\,|x(0)|^{3/2}\,(1 - x(0))^2 |1 - x(0)|^{1/2}$$
  satisfying $(V_1)$–$(V_2)$ (`IsDoubleWellPotential V 0 e₀`) an explicit minimal $0$-connection $q_0(t) = \frac{t^4}{1 + t^4} e_0$ on $(0, +\infty)$ between $\{0\}$ and $\{e_0\}$ together with two global $C^2$ solutions $q_1, q_2 : \mathbb{R} \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ of energy $0$ (`q₁ = entireConnectingOrbit 0 ⊤ q₀` and $q_2(t) = \mathbf{1}_{(0, \infty)}(t)\,q_0(t)$) that both extend $q_0$ from $[0, +\infty)$ with $q_1(0) = q_2(0) = 0$ and $\dot{q}_1(0) = \dot{q}_2(0) = 0$, while $q_1(-1) = \frac{1}{2} e_0 \neq 0 = q_2(-1)$.

- **Formalized statement**: Adding the hypothesis `LocallyLipschitz (gradient V)` (satisfied automatically whenever $V \in C^2$, see `locallyLipschitz_gradient_of_contDiff_two`) restores Cauchy–Lipschitz uniqueness on $E \times E$: `Papers.arxiv_2606_22031.eq_of_isWeakEulerLagrangeOn_top_of_eq` and `Papers.arxiv_2606_22031.IsCConnection.unique_entire_extension` (`Papers/arxiv_2606_22031/GlobalRegularity.lean`) prove that `entireConnectingOrbit α ω q` is the unique global $C^1$ weak extension of $q$ across contact times, instantiated on a concrete $d$-dimensional quartic double-well system in `entireConnectingOrbit_contDiff_two_and_unique_witness`.

## Source & Attribution

- **Title**: *Prescribed–energy connecting orbits for quasilinear conservative systems*
- **Author(s)**: Renan J. S. Isneri, Piero Montecchiari
- **Copyright**: Copyright © 2026 Renan J. S. Isneri, Piero Montecchiari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22031 (`arXiv:2606.22031`, `arXiv:2606.22031v1`); DOI: https://doi.org/10.1016/j.jde.2026.114667; *Journal of Differential Equations* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and mathematical remarks of `Piero-Renan_2026_.tex` are formalized in `namespace Papers.arxiv_2606_22031` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external `megatheorem` declarations, and zero open-conjecture hypotheses.

The formalization builds on shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`—including `MeasureTheory.IsNFunction`, `nFunctionOfDensity`, `OrliczSpace`, `TauCeti.HasWeakLineDerivOn`, `AbsolutelyContinuousOnInterval`, and `ODE.omegaLimitSet`—together with reusable $\Delta_2$-free one-dimensional Orlicz–Sobolev infrastructure in `PaperLib.Analysis.OrliczSobolev.Interval` and `PaperLib.Analysis.OrliczSobolev.IntervalCompactness`. Sections 2–3 and Sections 4.1–4.2 are stated in general Hilbert / finite-dimensional real inner product spaces (`InnerProductSpace ℝ E` with `[ProperSpace E]` where compactness is used), and Section 4.3 is stated on `EuclideanSpace ℝ (Fin N)` with its canonical integer lattice $\mathbb{Z}^N$.

One minor regularity clarification in Remark 3.20 (unique continuation across contact times when $V$ is only $C^1$) is documented with a counterexample and adjusted formulation in `## Formalization Notes`.

## Main Results

| Paper item | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Lemma 2.1: $C^1$ regularity of $g^{-1}$ on $E \setminus \{0\}$ | `IsQuasilinearProfile.contDiffAt_momentumInv`, `IsQuasilinearProfile.contDiffOn_momentumInv_compl_zero` | `Preliminaries.lean` |
| Lemma 3.1: nonnegativity and weak-star lower semicontinuity of $J_{c,I}$ | `actionOn_le_liminf_of_tendstoLocallyUniformly_weakStar`, `actionOn_le_liminf_of_tendstoWeaklyW1PhiLoc` | `Action.lean` |
| Lemma 3.2: action coercivity across potential barriers | `actionOn_Ioo_ge_of_sub_potential_ge` | `Action.lean` |
| Lemmas 3.4, 3.5, 3.6, and 3.7: $m_c \in (0, \infty)$, decay, concentration, and normalized minimizer existence | `minAction_pos`, `minAction_lt_top`, `tendsto_infDist_atBot_zero`, `tendsto_infDist_atTop_zero`, `exists_concentration_constants`, `exists_minimizer_admissibleSet`, `nonempty_normalizedMinimizerSet` | `Minimization.lean`, `ContactTimes.lean` |
| Lemmas 3.8, 3.9, 3.10, and 3.11: contact times, weak Euler–Lagrange system, energy conservation $E_q \equiv -c$, and $C^2$ regularity on $(\alpha_q, \omega_q)$ | `contactLeft_lt_contactRight`, `isWeakEulerLagrangeOn_contact`, `ae_energy_eq_neg_on_contact`, `contDiffOn_two_contact`, `hasDerivAt_momentumField_on_contact`, `energy_eq_neg_on_contact` | `ContactTimes.lean`, `Connections.lean` |
| Theorems 1.1 and 3.14: existence of minimal $c$-connections | `isMinimalCConnection_of_mem_normalizedMinimizerSet`, `exists_minimalCConnection_bounded`, `exists_minimalCConnection` | `Connections.lean` |
| Lemma 3.16, Propositions 3.17 and 3.18, and Remark 3.19: heteroclinic, reflected, homoclinic, and periodic brake-orbit global extensions; $\alpha$/$\omega$-limit sets and regular-value dichotomy | `IsCConnection.heteroclinic_properties`, `IsCConnection.reflectLeft_properties`, `IsCConnection.reflectRight_properties`, `IsCConnection.homoclinic_left`, `IsCConnection.homoclinic_right`, `IsCConnection.brake_properties`, `IsCConnection.entireConnectingOrbit_properties`, `IsCConnection.limitSet_subset_critical_level`, `exists_entire_brakeOrbit_of_regularValue` | `ReflectedOrbits.lean`, `GlobalOrbits.lean` |
| Remark 3.20: global $C^2$ regularity when $\phi(0) > 0$, uniqueness under locally Lipschitz $\nabla V$, and $C^1$ non-uniqueness counterexample | `IsCConnection.entireConnectingOrbit_contDiff_two`, `IsCConnection.unique_entire_extension`, `nonunique_extension_contDiff_one_witness` | `GlobalRegularity.lean` |
| Lemma 4.2 and Proposition 4.3: double-well potentials $(V_1)$–$(V_2)$ | `isSublevelSeparated_doubleWell_of_lt`, `hasBoundedMinimization_doubleWell_of_lt`, `exists_doubleWell_minimalCConnection`, `exists_doubleWell_entire_connectingOrbit`, `exists_doubleWell_brakeOrbit_of_regularValue` | `DoubleWell.lean` |
| Lemma 4.5 and Proposition 4.6: Duffing-like potentials $(V_3)$–$(V_4)$ | `isSublevelSeparated_duffing_of_lt`, `hasBoundedMinimization_duffing_of_lt`, `exists_duffing_minimalCConnection`, `exists_duffing_entire_connectingOrbit`, `exists_duffing_brakeOrbit_of_regularValue` | `Duffing.lean` |
| Lemmas 4.7, 4.8, 4.9, and 4.10: multiple pendulum potentials $(V_5)$–$(V_6)$, cell decomposition, displacement bound, uniform bounded minimization, and unit-cell minimal $c$-connections | `isSublevelSeparated_pendulumUnitCell`, `exists_disp_bound_of_actionOn_le`, `hasBoundedMinimization_pendulumUnitCell`, `exists_pendulum_minimalCConnection_unitCell` | `Pendulum.lean` |
| Proposition 4.11 and Remark 4.12: multiplicity $k_c \ge N$ of geometrically distinct minimal $c$-connections generating $\mathbb{Z}^N$ | `exists_pendulum_multiplicity`, `not_areLatticeTimeEquivalent_of_ne_of_ne_neg` | `PendulumMultiplicity.lean` |

## Module Map

- `Papers/arxiv_2606_22031.lean`: top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2606_22031/Profiles.lean`: structural profile conditions $(\phi_1)$–$(\phi_2)$ (`IsQuasilinearProfile`), Simonenko and scaling bounds, conjugate momentum field `momentumField`, radial inverse `momentumInv`, homeomorphism `momentumHomeomorph`, and energy `energy`.
- `Papers/arxiv_2606_22031/Preliminaries.lean`: Fréchet derivative of $g$, Lemma 2.1, weak Euler–Lagrange equations (`IsWeakEulerLagrangeOn`), sublevel separation $(\mathcal{V}_c)$ (`IsSublevelSeparated`), bounded minimization $(\mathcal{J}_c)$ (`HasBoundedMinimization`), and `EReal` intervals/endpoint filters.
- `Papers/arxiv_2606_22031/Action.lean`: Orlicz–Sobolev curves (`IsW1PhiCurve`), admissible classes $\mathcal{X}_c$ and $\Gamma_c$, action functional $J_{c,I}$ and minimal value $m_c$, weak-star lower semicontinuity (Lemma 3.1), and coercivity (Lemma 3.2).
- `Papers/arxiv_2606_22031/Minimization.lean`: crossing extraction, $m_c \in (0, \infty)$ (Lemma 3.4), asymptotic decay (Lemma 3.5), concentration bounds (Lemma 3.6), and existence of minimizers in $\Gamma_c$ (Lemma 3.7).
- `Papers/arxiv_2606_22031/ContactTimes.lean`: normalized minimal set $\mathcal{M}_c$, contact times $\alpha_q < 0 < \omega_q$ (equations (3.17)–(3.18)), contact properties (Lemma 3.8), and weak Euler–Lagrange satisfaction on $(\alpha_q, \omega_q)$ (Lemma 3.9).
- `Papers/arxiv_2606_22031/Connections.lean`: positive time-dilation variations, almost-everywhere energy conservation (Lemma 3.10), classical $C^2$ regularity on $(\alpha_q, \omega_q)$ (Lemma 3.11), minimal $c$-connections (Section 3.2), and Theorems 1.1 and 3.14.
- `Papers/arxiv_2606_22031/OrbitExtensions.lean`: reflection operators `reflectLeft` and `reflectRight` (Section 3.3), periodic `brakeOrbit`, unified `entireConnectingOrbit`, `alphaLimitSet`, and weak Euler–Lagrange gluing across finite contact times.
- `Papers/arxiv_2606_22031/ReflectedOrbits.lean`: heteroclinic global properties, reflected extension regularity (Lemma 3.16), and homoclinic entire weak solutions (Proposition 3.17).
- `Papers/arxiv_2606_22031/GlobalOrbits.lean`: periodic brake orbits (Proposition 3.18), unified properties of `entireConnectingOrbit`, $\alpha$- and $\omega$-limit set critical-point inclusions (Section 3.3), and the regular-value dichotomy (Remark 3.19).
- `Papers/arxiv_2606_22031/GlobalRegularity.lean`: global $C^2$ regularity when $\phi \in C^1([0, \infty))$ and $\phi(0) > 0$, global uniqueness under `LocallyLipschitz (gradient V)`, and a sharpness counterexample for $V \in C^1$ (Remark 3.20).
- `Papers/arxiv_2606_22031/DoubleWell.lean`: double-well potentials $(V_1)$–$(V_2)$, threshold $c^* \in (0, \nu_0]$, Lemma 4.2, and Proposition 4.3.
- `Papers/arxiv_2606_22031/Duffing.lean`: Duffing-like potentials $(V_3)$–$(V_4)$, boundary geometry of $C_0$ (Section 4.2), Lemma 4.5, and Proposition 4.6.
- `Papers/arxiv_2606_22031/Pendulum.lean`: $\mathbb{Z}^N$-periodic pendulum potentials $(V_5)$–$(V_6)$, cell decomposition (Lemma 4.7), displacement bound (Lemma 4.8), uniform bounded minimization (Lemma 4.9), and normalized minimal $c$-connections (Lemma 4.10).
- `Papers/arxiv_2606_22031/PendulumMultiplicity.lean`: inductive multiplicity of $k_c \ge N$ minimal $c$-connections generating $\mathbb{Z}^N$ (Proposition 4.11), geometric distinctness under time shifts/reflections and $\mathbb{Z}^N$-translations (Remark 4.12), and global entire/brake-orbit corollaries.
