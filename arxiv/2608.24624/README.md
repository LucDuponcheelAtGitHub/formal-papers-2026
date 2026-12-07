# Isonormal Potentials in One Degree of Freedom (`arXiv:2608.24624v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Treschev, *Isonormal potentials in one degree of freedom*
(`arXiv:2608.24624v1`, compiled from `isonormal_01.tex`), organized
inside `namespace Papers.arxiv_2608_24624` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Dmitry Treschev, *Isonormal potentials in one degree of freedom*, `arXiv:2608.24624v1`
(https://arxiv.org/abs/2608.24624), compiled from `isonormal_01.tex`.

All amended statements and counterexamples below are formalized and verified under standard Lean
axioms in `namespace Papers.arxiv_2608_24624`.

---

### 1. Transport-Equation Sign Convention Between (2.2)/(5.1) and (2.4)/(4.1)

- **Source location**: `isonormal_01.tex`, Section 2, lines 301 and 306 (equation (2.4)); Section 4,
  line 425 (equation (4.1)); and Section 5, line 489 (equation (5.1)).
- **Note**: Along trajectories of the auxiliary Hamiltonian system
  $dx/d\delta = \partial F / \partial y$, $dy/d\delta = -\partial F / \partial x$ ((2.1),
  line 274), differentiating the invariance relation
  $\mathcal{H}(x(\delta), y(\delta), \delta) = H(x(0), y(0))$ for
  $\mathcal{H}(x, y, \delta) = y^2 / 2 + v(x, \delta)^2 / 2$ yields
  $\partial_\delta \mathcal{H} = \partial_x F \, \partial_y \mathcal{H} - \partial_y F \, \partial_x \mathcal{H}$
  (equation (2.2)). Expanding $F = \sum_{k=0}^\infty y^k f_k(x, \delta)$ (equation (2.3)) gives
  the $y^0$-balance $\partial_\delta v = -f_1 \partial_x v$ rather than
  $\partial_\delta v = +f_1 \partial_x v$ (printed in lines 301 and 306), while all higher-degree
  homological equations $(2k + 1) f_{2k+1} v \partial_x v - \partial_x f_{2k-1} = 0$ ($k \ge 1$) in
  (2.4) and (2.5) are homogeneous and remain unchanged. Consistently, differentiating the Section 5
  characteristic implicit formula
  $v(x, \delta) = v_0\big(x - \varphi(v(x, \delta)) \delta\big)$ ((5.1), line 489)
  with respect to $\delta$ gives $\partial_\delta v = -\varphi(v) \partial_x v$ rather than the
  `+`-sign printed in (4.1) ($\partial_\delta v = +\varphi(v) \partial_x v$, line 425).
  Because both signs flip simultaneously between Section 2 and Section 5, the two sign slips cancel
  each other in Section 5, leaving (5.2), (5.3), (2.5), and Theorem 1 unaffected.
- **Counterexample in Lean**: For the normalized coordinate $v_0(x) = x$ and the even generator
  $\varphi(u) = u^2$, the unique real-analytic solution of (5.1) with $v(0, \delta) = 0$
  is $v(x, \delta) = 2x / (1 + \sqrt{1 + 4\delta x})$
  (`Papers.arxiv_2608_24624.explicitImplicitCounterexample` in
  `Papers/arxiv_2608_24624/PotentialEvolutionFormal.lean`). Theorem
  `Papers.arxiv_2608_24624.explicitImplicitCounterexample_implicit_eq` verifies
  $v(x, \delta) = x - \delta v(x, \delta)^2$ whenever $1 + 4\delta x > 0$, theorem
  `Papers.arxiv_2608_24624.deriv_delta_explicitImplicitCounterexample_eq_neg` proves
  $\partial_\delta v = -v^2 \partial_x v$, and theorem
  `Papers.arxiv_2608_24624.deriv_delta_explicitImplicitCounterexample_ne_pos` shows that at
  $(x, \delta) = (1/4, 0)$, $\partial_\delta v(1/4, 0) = -1/16 \ne +1/16 = +v(1/4, 0)^2 \partial_x v(1/4, 0)$.
- **Formalized resolution**: Section 4 formalizes Proposition 4.1 and Corollaries 4.1–4.2 with a
  general scalar multiplier $s \in \mathbb{C}$ in
  $\partial_\delta v = s \cdot \varphi(v, \delta) \partial_x v$ (`formalPdeSol`,
  `exists_unique_formalPde`, and Corollary 4.1 in `PotentialEvolutionFormal.lean`;
  `exists_analytic_pde_solution` and Corollary 4.2 in `PotentialEvolution.lean`), covering both
  $s = +1$ ((4.1) as printed) and $s = -1$ ((5.1)), while Sections 2 and 5
  (`NormalizingHomotopy.lean`, `AuxHamiltonian.lean`, `FlowSymplectic.lean`) carry out the
  normalizing Hamiltonian flow with $\partial_\delta v = -\varphi(v) \partial_x v$.

---

### 2. Linear-Coefficient Hypothesis $h'(0) = -1$ in Lemma 6.1

- **Source location**: `isonormal_01.tex`, Section 6, lines 537–550 (Lemma 6.1).
- **Note**: In Section 3 (line 391), the set of involutions $\mathcal{F}_{\mathrm{inv}}$
  consists of convergent series $h(x) = \sum_{j=1}^\infty h_j x^j$ satisfying both $h_1 = -1$ and
  $h \circ h = \mathrm{id}$. Lemma 6.1 states that for an arbitrary $h \in \mathcal{F}_*$ (which only
  requires $h(0) = 0$ and $h'(0) \ne 0$), three conditions are equivalent: (A)
  $h \in \mathcal{F}_{\mathrm{inv}}$; (B) for every $k \in \mathbb{N} = \{1, 2, \dots\}$, the small-circle
  contour integral $I_{2k+1} := \oint (z - h(z))^{-(2k+1)}\, dz$ vanishes; and (C)
  $h = v^{-1} \circ (-\mathrm{id}) \circ v$ for some $v \in \mathcal{F}_*$. While (A) and (C) are
  equivalent for every $h \in \mathcal{F}_*$, the implication (B) $\implies$ (A) in the proof
  (lines 564–569, equation (6.1)) writes the inverse of $\zeta = z - h(z)$ as
  $z = \zeta / 2 + \varphi(\zeta)$ with $\varphi(\zeta) = O(\zeta^2)$, which requires
  $(z - h(z))'(0) = 2$, i.e., $h'(0) = -1$. Note that when Lemma 6.1 is applied in the proof of
  Proposition 3.1 (line 595), the paper first verifies
  $(\mathrm{id} - \psi \circ v)'(0) = -1$, so Proposition 3.1 is unaffected.
- **Counterexample in Lean**: For the convergent linear coordinate $h(z) = 2z \in \mathcal{F}_*$,
  $z - h(z) = -z$, so for every radius $R > 0$ and every $k \ge 1$,
  $\oint_{C(0, R)} (z - h(z))^{-(2k+1)}\, dz = -\oint_{C(0, R)} z^{-(2k+1)}\, dz = 0$ because
  $2k + 1 \ge 3 \ne 1$, yet $h'(0) = 2 \ne -1$ and $(h \circ h)(z) = 4z \ne z$. This is proved in
  `Papers.arxiv_2608_24624.lem_inv_counterexample_homothety_two`
  (`Papers/arxiv_2608_24624/Involutions.lean`).
- **Formalized resolution**: In `Papers/arxiv_2608_24624/Involutions.lean`, theorem
  `Papers.arxiv_2608_24624.isInvolution_iff_exists_convergent_coordInvolution` proves (A) $\iff$
  (C) unconditionally for all $h \in \mathcal{F}_*$, while theorems
  `Papers.arxiv_2608_24624.isInvolution_iff_circleIntegral_eq_zero` and
  `Papers.arxiv_2608_24624.lem_inv_repaired_tfae` establish the full equivalence (A) $\iff$ (B)
  $\iff$ (C) under the additional hypothesis `coeff 1 h.toPowerSeries = -1` ($h'(0) = -1$).

## Source & Attribution

- **Title**: *Isonormal potentials in one degree of freedom*
- **Author(s)**: Dmitry Treschev
- **Copyright**: Copyright © 2026 Dmitry Treschev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24624 (`arXiv:2608.24624v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2608.24624v1`
(`isonormal_01.tex`) is formalized and machine-checked **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero extra axioms. Two minor discrepancies in the source
preprint—the sign convention between (5.1) and (4.1)/(2.4) and the missing linear-coefficient
hypothesis `h'(0) = -1` in Lemma 6.1—are documented in `## Formalization Notes` alongside compiled
counterexamples and amended statements.

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_24624.FormalSeries` | Section 3 | Power-series spaces `ℱ`, `ℱ_*`, `ℱ_odd`, `ℱ_even`, `ℱ_inv`; `coordInvolution` (`h_v`), `oddInversePart` (`ψ_v`); identity `id - h_v = ψ_v ∘ v` (3.2); uniqueness `unique_involution_odd_factorization` (Proposition 3.1); bijection `ℱ_* ≃ ℱ_{odd *} × ℱ_inv`; convergent-Taylor bridge. |
| `Papers.arxiv_2608_24624.Involutions` | Section 6 | Counterexample `lem_inv_counterexample_homothety_two` (`h(z) = 2z`) and amended Lemma 6.1 (`lem_inv_repaired_tfae`); contour-residue change-of-variables; recursive contour proof `prop_uni_via_contour_recursion` of Proposition 3.1. |
| `Papers.arxiv_2608_24624.AreaInvariant` | Section 1 (`⇒`) | Canonical definitions (`hamiltonian`, `potentialFromCoord`, `IsNormalizedCoord`, `IsSymplecticAt`, `IsIsonormal`, `equivalence_isIsonormal`), real-analytic local inverse and complexification bridge, sublevel Lebesgue area invariance, and necessity `isonormal_implies_oddInversePart_eq` / `isonormal_implies_formal_oddInversePart_eq`. |
| `Papers.arxiv_2608_24624.QuadratureIsochronicity` | Section 1 (ODE & Quadrature) | Nondegenerate critical minimum, periodic orbits and minimal period `periodOfEnergy`, Abel/Landau–Lifshitz quadrature `quadrature_chi_form` / `quadrature_energy_form` (equation (1.5)), period determination of `oddInversePart`, local isochronicity `IsLocalIsochronous`, and Gorni–Zampieri criterion (`gorni_zampieri_isochronous_tfae`). |
| `Papers.arxiv_2608_24624.PotentialEvolutionFormal` | Section 4 (Formal & Formalization note) | Counterexample `explicitImplicitCounterexample` (`2x / (1 + √(1 + 4δx))`) to (5.1) vs (4.1); formal signed transport solution `formalPdeSol`; existence/uniqueness `exists_unique_formalPde`; involution invariance (4.3) (`hasDerivWithinAt_involution_comp_eq_zero`); Corollary 4.1 (`oddInversePart_eq_of_formalPde`). |
| `Papers.arxiv_2608_24624.PotentialEvolution` | Section 4 (Analytic) | Analytic evolution `exists_analytic_pde_solution` (Proposition 4.1) and Corollary 4.2 (`oddInversePart_const_of_ave_plus_pde`) for the signed transport PDE `∂_δ v = s φ(v, δ) ∂_x v`. |
| `Papers.arxiv_2608_24624.NormalizingHomotopy` | Section 5 (Homotopy) | Real-coefficient series `IsRealSeries`, canonical odd coordinate `hatCoord` / `canonicalOddCoord`, even auxiliary series `thetaSeries` (`ϑ`) and `phiSeries` (`φ`), and jointly real-analytic normalizing homotopy `exists_realAnalytic_potentialEvolution`. |
| `Papers.arxiv_2608_24624.AuxHamiltonian` | Section 2 | Homological hierarchy (`auxCoeffSeq`, `homologicalOp`, `auxFullCoeffSeq_homological_eq`), operator `(1/v) ∂_v` and evenness test `isEvenSeries_iff_iterated_invXDeriv_coeff_one_eq_zero`, Cauchy estimate `lem_conver_bound` / `lem_conver_sSup` (Lemma 2.1), and convergent auxiliary Hamiltonian `exists_realAnalytic_auxHamiltonian` solving (2.2). |
| `Papers.arxiv_2608_24624.FlowSymplectic` | Sections 2 & 5 (`⇐`) | Banach-space analytic implicit-function construction of the real-analytic symplectic time-`1` flow `exists_realAnalytic_time_one_flow` (`Φ₁`), `isIsonormal_canonicalOddCoord`, and sufficiency `oddInversePart_eq_implies_isIsonormal` / `odd_inverse_eq_implies_isIsonormal`. |
| `Papers.arxiv_2608_24624.IsonormalCriterion` | Section 1 (Main Criteria) | Assembled Theorem 1 (`theorem1_isonormal_iff_odd_inverse_eq`, `theorem1_isonormal_iff_oddInversePart_eq`, `theorem1_isonormal_iff`, `theorem1_isonormal_iff_periodOfEnergy_eventuallyEq`), Corollaries 1.1–1.2, `theorem1_iso_iff_isLocalIsochronous`, and domain witnesses. |

Root export module: [Papers/arxiv_2608_24624.lean](Papers/arxiv_2608_24624/).

## Main Results & Concrete Witnesses

- **Theorem 1 (equation (1.4))**:
  `theorem1_isonormal_iff_odd_inverse_eq`, `theorem1_isonormal_iff_oddInversePart_eq`,
  `theorem1_isonormal_iff`, and `theorem1_isonormal_iff_periodOfEnergy_eventuallyEq` prove that
  two normalized analytic potentials $V_0 = v_0^2/2$ and $V_1 = v_1^2/2$ are isonormal if and only
  if $v_0^{-1}(z) - v_0^{-1}(-z) = v_1^{-1}(z) - v_1^{-1}(-z)$ near $0$, equivalently if and only
  if their oscillation periods $T_0(E)$ and $T_1(E)$ coincide for small $E > 0$.
- **Corollary 1.1**:
  `corollary1_1_canonicalOddCoord` and `corollary1_1_even_potential` realize the canonical even
  partner $V_e = v_e^2/2$ of any potential $V = v^2/2$ with $v_e^{-1}(z) = (v^{-1}(z) - v^{-1}(-z))/2$.
- **Corollary 1.2**:
  `corollary1_2_formal` and `corollary1_2_realAnalytic` characterize isonormality via factorization
  $v_i = \psi^{-1} \circ (\mathrm{id} - h_i)$ with a shared odd coordinate $\psi$ and involutions
  $h_0, h_1$.
- **Isochronicity & Concrete Witnesses**:
  - `theorem1_iso_iff_isLocalIsochronous` recovers local isochronicity as isonormality to $x^2/2$.
  - **Non-even isochronous potential**: `cayleyIsoCoord` $v(x) = x(1+x)/(1+2x)$ with involution
    $h(x) = -x/(1+2x)$ satisfies `isIsonormal_id_cayleyIsoCoord` and `cayleyPotential_not_even`.
  - **Non-isochronous odd potential**: `cubicCoord` $v(x) = x + x^3$ satisfies
    `isNormalizedCoord_cubicCoord`, `not_isIsonormal_id_cubicCoord`, and
    `not_isLocalIsochronous_cubicCoord`.
