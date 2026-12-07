# Formalization of *Geometric Dissipation Structures and the Koszul Form* (`arXiv:2609.30976v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Geometric Dissipation Structures and the Koszul Form*
- **Author(s)**: Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, Nozah Mba Frankel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.30976 (`arXiv:2609.30976v1`); arXiv math.DG (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Summary & Scope

This directory contains a Lean 4 formalization of `Manuscript1.tex`
(`arXiv:2609.30976v1`), proved entirely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

All sound definitions, propositions, and theorems from Sections 2, 3, 4, 5, and 7 (plus Appendices
A1–A2) are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers—including
formal counterexamples and sharp repairs for the local sign, normalization, and domain discrepancies
discovered in Sections 3–5 (documented in [Formalization Notes](#formalization-notes)). In Section 6, the sound
para-Kähler geometry and exact 3D Fisher–Souriau Gaussian normalization are proved, while the
literal Berezin Hilbert space and reproducing-kernel asymptotic statement of Theorem 7
(`thm:berezin_koszul`) is **formally refuted** under standard Lean axioms (see
[Formalization Notes](#formalization-notes) §6 below). Section 7 (Theorem 8,
`thm:kostant_bilagrangian`) is logically independent of Section 6 and is proved in full together
with an explicit non-vacuity witness on `(ℝ × ℝ, stdSymplecticForm, volume)`.

---

## Module Map & Paper Correspondence

### Paper Modules (`Papers/arxiv-2609.30976/`)

| Module | Paper Section(s) | Main Results Formalized |
| --- | --- | --- |
| `LiePreliminaries.lean` | §2.1–2.3 (`def:1`–`def:7`, `prop:1`, `prop:2`) | Lie algebras, `sl(n, 𝕂)` & `so(n)` dimensions, adjoint/coadjoint representations, KKS symplectic form, Souriau cocycle metric, foliations, orbit foliations |
| `Preliminaries.lean` | §2.4–2.7 | Hessian metrics & Koszul 1-form, bi-Lagrangian webs, Hamiltonian actions & momentum maps, Libermann foliations, Cayley homeomorphism `ℍ ≃ₜ 𝔻`, `sl(2, ℝ)` basis & trace pairing |
| `UpperHalfPlaneMomentMap.lean` | §3 Theorem 3 (`Manuscript1.tex:589-754`) | Kähler symplectic form `ω_ℍ`, `SL(2, ℝ)` fundamental fields `X₁, X₂, X₃`, Wirtinger derivatives, equivariant moment map `J : ℍ → sl*(2, ℝ)` (`poincareHalfPlane_equivariant_momentMap`) |
| `KoszulLegendre.lean` | §3 `tho1` & Apps. A1–A2 (`Manuscript1.tex:756-775, 824-844, 1812-1854`) | Koszul cones `Ω, Ω₋, Ω₊`, potential `Φ`, Legendre diffeomorphism `Θ` and sharp inverse `Θ⁻¹`, conjugate potential `Φ*`, Fisher–Souriau Hessian metric `I₊ = -Hess Φ`, counterexamples to Appendix A2 & printed Legendre relation |
| `GibbsPartition.lean` | §3 `tho1` (`Manuscript1.tex:756-823`) | Poincaré-measure partition function (`scaledPartitionFn_eq`, `partitionFn_eq`, `halfPartitionFn_eq`), upper-nappe divergence counterexample, covariant Gibbs densities, Eq. (5) disproof, mean momentum, Shannon entropy (`koszul_gibbs_thermodynamics`) |
| `CoadjointAndLibermann.lean` | §4 Casimir & §5 `tho3` Part 1 (`Manuscript1.tex:850-893, 944-1053`) | Quadratic Casimir `H = -2`, `{z, H} = 0`, Poisson algebra of `J₁, J₂, J₃`, coadjoint orbit bijection `ℍ ≃ lowerHyperboloidSheet`, rank-0 point and rank-2 full Libermann foliations (`poincareHalfPlane_libermann_and_coadjointOrbit`) |
| `MetriplecticFlow.lean` | §4 `tho2` & §5 `tho3` Part 2 (`Manuscript1.tex:850-932, 951, 1054-1082`) | Metriplectic vector field `(z, S)`, Poincaré gradient-flow & orthogonality identities, unique equilibrium `z_eq(β)`, global Riccati flow & exponential convergence on `Ω₊`, Lyapunov monotonicity, transversality to Libermann point foliation on `ℍ \ {z_eq(β)}` (`metriplectic_flow_poincareHalfPlane`, `metriplecticVectorField_transverse_libermann`) |
| `BerezinQuantization.lean` | §6 `thm:berezin_koszul` (`Manuscript1.tex:1094-1310`) | Para-Kähler & bi-Lagrangian structure on `ℍ`, para-holomorphic constraint `∂_x f = 0`, second-order Taylor expansion of `Φ`, exact 3D Fisher–Souriau Gaussian normalization (`fisherSouriau_gaussian_normalization`), and formal refutation of `ℋ_k(ℍ)` and `K_k` asymptotic (`poincareHalfPlane_paraKahler_and_berezin_refutation`) |
| `KostantQuantization.lean` | §7 `thm:kostant_bilagrangian` (`Manuscript1.tex:1317-1391`) | Complementary real polarizations `𝒫₁, 𝒫₂`, Kostant polarized state spaces, Koszul-shifted prequantum connection `∇̃ = ∇ + (i/ħ) β`, leafwise flatness iff `d(β|_{ℱ_i}) = 0`, dissipative BKS pairing, and Darboux Gaussian non-vacuity witness (`kostant_biLagrangian_quantization`, `darbouxKostantQuantization_nonvacuous`) |

### Reusable Symplectic Library Modules (`PaperLib/Geometry/Symplectic/`)

- `PaperLib.Geometry.Symplectic.DistributionOrthogonal`: Symplectic orthogonal complements of smooth distributions on symplectic manifolds.
- `PaperLib.Geometry.Symplectic.LibermannFoliation`: Symplectically complete (Libermann) foliations and Poisson-bracket characterization.
- `PaperLib.Geometry.Symplectic.BiLagrangian`: Lagrangian foliations and complementary bi-Lagrangian structures.
- `PaperLib.Geometry.Symplectic.ParaKahler`: Split-complex structures, para-Hermitian forms, split Nijenhuis tensor, and para-Kähler manifolds.
- `PaperLib.Geometry.Symplectic.PrequantumConnection`: Complex prequantum connections, Hermitian compatibility, curvature, gauge shifts, and leafwise flatness.

---

## Verification

Build and inspect the top-level module with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2609_30976'
```

## Formalization Notes

This document records verified mathematical discrepancies found during the Lean 4 formalization of
Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu
Ngaha, and Nozah Mba Frankel, *"Geometric Dissipation Structures and the Koszul Form"*
(`Manuscript1.tex`, `arXiv:2609.30976v1`, 2026-09-25). Every
discrepancy below is backed by a machine-checked counterexample (and, where repairable, a sharp
repaired theorem) proved strictly under standard Lean axioms in `namespace Papers.arxiv_2609_30976`.

---

### 1. Section 3, Theorem `tho1` (`Manuscript1.tex:760-797`): Open Cone Nappe & Partition Normalization

- **Compiled statement**: Defines the open cone
  $\Omega = \{\beta \in \mathfrak{sl}(2,\mathbb{R}) \mid \beta_1^2 - \beta_2^2 - \beta_3^2 > 0\}$
  (`Manuscript1.tex:760-761`) and states (`Manuscript1.tex:790-797`) that
  $\chi(\beta) = \int_{\mathbb{H}} e^{-\langle J(z,\bar{z}), \beta\rangle} d\lambda(z) = 2\pi e^{-\sqrt{q}}/\sqrt{q}$
  with $q = \beta_1^2 - \beta_2^2 - \beta_3^2$.
- **Discrepancy**:
  1. Because $J_1(z) = -(1 + x^2 + y^2)/y < 0$ on $\mathbb{H}$, the integrand
     $e^{-\langle J(z), \beta\rangle}$ is bounded below by $1$ on the upper nappe
     $\Omega_+ = \{\beta \in \Omega \mid \beta_1 > 0\}$ (for instance at $\beta = \alpha_1$), so
     the Poincaré-measure integral diverges on $\Omega_+$.
     - Counterexample: `Papers.arxiv_2609_30976.not_integrable_partitionFn_upperCone_witness`
       and `Papers.arxiv_2609_30976.not_integrable_exp_neg_momentMap_basis_zero`.
  2. On the lower nappe $\Omega_- = \{\beta \in \Omega \mid \beta_1 < 0\}$, with the moment map
     $J$ from Section 3 Theorem 3 ($J_1^2 - J_2^2 - J_3^2 = 4$), the exact unscaled integral is
     $\int_{\mathbb{H}} e^{-\langle J(z), \beta\rangle} d\lambda(z) = \pi e^{-2\sqrt{q}} / \sqrt{q}$,
     whereas the paper's formula $2\pi e^{-\sqrt{q}} / \sqrt{q}$ corresponds to the half-scaled
     exponent $\int_{\mathbb{H}} e^{-\frac{1}{2}\langle J(z), \beta\rangle} d\lambda(z)$.
- **Sharp repair**: Both exact evaluations on $\Omega_-$ (and general scaling $c > 0$) are proved
  in `Papers.arxiv_2609_30976.scaledPartitionFn_eq`, `Papers.arxiv_2609_30976.partitionFn_eq`,
  and `Papers.arxiv_2609_30976.halfPartitionFn_eq`.

---

### 2. Section 3, Theorem `tho1` & Appendix A2 (`Manuscript1.tex:773-781, 1829-1833`): Inverse Legendre Map, Dual Relation & Gibbs Prefactor

- **Compiled statements**:
  1. Appendix A2 (`Manuscript1.tex:1830-1832`) gives the inverse of $Q = \Theta(\beta) = d\Phi(\beta)$
     from Appendix A1 (`Manuscript1.tex:1818-1824`) as
     $\beta_1 = 4Q_1 / (\sqrt{1 + 8R}(1 + \sqrt{1 + 8R}))$,
     $\beta_{2,3} = -4Q_{2,3} / (\sqrt{1 + 8R}(1 + \sqrt{1 + 8R}))$ with
     $R = \sqrt{Q_1^2 - Q_2^2 - Q_3^2}$.
  2. Theorem `tho1` (`Manuscript1.tex:773-775`) states the Legendre relation
     $\beta_i = Q_i \frac{\partial \Phi(\Theta^{-1}(Q))}{\partial Q_i} - \frac{\partial \Phi(\Theta^{-1}(Q))}{\partial Q_i}$.
  3. Equation (5) (`Manuscript1.tex:780`) writes the covariant Gibbs density as
     $p(z,\bar{z}) = \frac{\exp(\langle Q, \Theta^{-1}(Q)\rangle)}{2\pi \sqrt{q(\Theta^{-1}(Q))}} \exp(-\langle J(z,\bar{z}), \Theta^{-1}(Q)\rangle)$.
- **Discrepancies**:
  1. At $\beta = \pm \alpha_1$ (where $Q = \pm 2\alpha_1^*$ and $R = 2$), the Appendix A2 formula
     evaluates to $\pm \frac{8}{\sqrt{17}(1+\sqrt{17})}\alpha_1 \neq \pm \alpha_1$.
     - Counterexamples: `Papers.arxiv_2609_30976.appendixA2ClaimedInv_koszulLegendreMap_neg_ne`
       and `Papers.arxiv_2609_30976.appendixA2ClaimedInv_koszulLegendreMap_pos_ne`.
  2. At $Q = \pm 2\alpha_1^*$, the right-hand side of the printed Legendre relation evaluates to
     $Q_1 - 1$ times $\partial_{Q_1}(\Phi \circ \Theta^{-1})$, which does not equal $\beta_1 = \pm 1$.
     - Counterexamples: `Papers.arxiv_2609_30976.printedLegendreRelation_neg_ne` and
       `Papers.arxiv_2609_30976.printedLegendreRelation_pos_ne`.
  3. In Equation (5), $1/\chi_{\mathrm{paper}}(\beta) = \sqrt{q} e^{\sqrt{q}}/(2\pi) = \sqrt{q} e^{\langle Q, \beta\rangle - 1}/(2\pi)$
     has $\sqrt{q}$ in the numerator and $-1$ in the exponent. At $\beta = -2\alpha_1 \in \Omega_-$
     ($Q = \Theta(\beta)$), the printed formula integrates to $e^{-1}/8 \neq 1$ (and to $e/4 \neq 1$
     even with the half-scaled exponent $-\frac{1}{2}\langle J, \beta\rangle$).
     - Counterexamples: `Papers.arxiv_2609_30976.integral_paperClaimedGibbsDensity_ne_one` and
       `Papers.arxiv_2609_30976.integral_paperClaimedHalfGibbsDensity_ne_one`.
- **Sharp repairs**:
  - Exact inverse on $\Omega^* = \{Q \mid Q_1^2 - Q_2^2 - Q_3^2 > 1\}$:
    $\beta_1 = Q_1 / (R(R-1))$, $\beta_2 = -Q_2 / (R(R-1))$, $\beta_3 = -Q_3 / (R(R-1))$ (and
    $R(R-2)$ for the unscaled potential $\Phi_{\mathrm{true}}$), proved to be global smooth
    bijections in `Papers.arxiv_2609_30976.bijOn_koszulLegendreMap_cone` and
    `Papers.arxiv_2609_30976.bijOn_partitionKoszulLegendreMap_lowerCone`.
  - Exact Legendre dual relation $\beta = d\Phi^*(Q)$ where
    $\Phi^*(Q) = \langle Q, \Theta^{-1}(Q)\rangle - \Phi(\Theta^{-1}(Q))$, proved in
    `Papers.arxiv_2609_30976.fderiv_koszulConjugatePotential_apply`.
  - Exact normalized Gibbs densities in terms of $Q$ and $\Theta^{-1}(Q)$: proved in
    `Papers.arxiv_2609_30976.halfGibbsDensity_of_koszulLegendreInv` and
    `Papers.arxiv_2609_30976.gibbsDensity_of_partitionKoszulLegendreInv`.

---

### 3. Section 3 & Section 6 (`Manuscript1.tex:824-844, 1215-1217, 1259-1269`): Sign Definiteness of the Koszul Hessian

- **Compiled statement**: Calls $\Phi(\beta) = -\ln(2\pi) + \sqrt{q} + \frac{1}{2}\ln q + C$ convex
  on $\Omega$ (`Manuscript1.tex:1215`) and identifies $I(\beta) = \mathrm{Hess}\,\Phi(\beta)$ as
  the positive-definite Fisher–Souriau Riemannian metric (`Manuscript1.tex:824-844, 1259-1269`).
- **Discrepancy**: The explicit matrix in `Manuscript1.tex:828-843` and `1838-1854` is indeed
  $\mathrm{Hess}\,\Phi(\beta)$, but it is **negative definite** on all of $\Omega$, with
  $\det(\mathrm{Hess}\,\Phi(\beta)) = -(1 + \sqrt{q})^2 / q^3 < 0$. The positive-definite
  Fisher–Souriau metric is $I_+(\beta) = -\mathrm{Hess}\,\Phi(\beta) = \mathrm{Hess}(\ln \chi(\beta))$,
  with $\det(I_+(\beta)) = (1 + \sqrt{q})^2 / q^3 > 0$.
  - Counterexamples: `Papers.arxiv_2609_30976.hessianBilinForm_koszulPotential_neg_of_ne_zero`,
    `Papers.arxiv_2609_30976.not_posDef_koszulPotential`, and
    `Papers.arxiv_2609_30976.koszulHessianMatrix_det_lt_zero`.
- **Sharp repair**: `Papers.arxiv_2609_30976.isHessianMetric_neg_koszulPotential` and
  `Papers.arxiv_2609_30976.fisherSouriauMatrix_posDef` establish that $-\Phi$ defines a smooth
  positive-definite Hessian metric on $\Omega$ with determinant $(1 + \sqrt{q})^2 / q^3 > 0$.

---

### 4. Section 4, Theorem `tho2` (`Manuscript1.tex:854, 905-927`): Entropy Formula & Metric Contraction

- **Compiled statements**:
  1. Writes the Legendre entropy as $S(\eta) = 1 - \Phi(\beta)$ (`Manuscript1.tex:854`).
  2. Derives $(z, S) = \frac{2i}{q}(\beta_1(1+z^2) - 2\beta_2 z + \beta_3(1-z^2))$ via the
     contraction $-\sum_{i,k} \eta^{ik} \frac{\partial z}{\partial J_i} \frac{\partial S}{\partial J_k}$
     (`Manuscript1.tex:905-927`).
- **Discrepancies**:
  1. The Shannon entropy of the Gibbs density equals the Legendre conjugate
     $S(\beta) = \langle Q, \beta\rangle - \Phi(\beta) = 1 + \sqrt{q} - \Phi(\beta) = 1 + \ln(2\pi) - \frac{1}{2}\ln q$
     (not $1 - \Phi(\beta)$, which omits $+\sqrt{q}$).
     - Counterexample: `Papers.arxiv_2609_30976.shannonEntropy_halfGibbsDensity_ne_one_sub_koszulPotential`
       (at $\beta = -\alpha_1$).
  2. Contracting the real Koszul Hessian with $\beta = \partial S/\partial Q$ yields
     $I(\beta)\beta = \frac{1}{q}(-\beta_1, \beta_2, \beta_3)^T$ (`Papers.arxiv_2609_30976.koszulHessianMatrix_mulVec_coords`),
     which gives a real combination of $X_k$ rather than the imaginary factor $2i$ and $+\beta_3$
     sign of $(z, S)$.
- **Sharp repair**: `Papers.arxiv_2609_30976.shannonEntropy_halfGibbsDensity` and
  `Papers.arxiv_2609_30976.shannonEntropy_gibbsDensity` prove the exact Shannon entropies, and
  `Papers.arxiv_2609_30976.metriplectic_flow_poincareHalfPlane` proves the exact Poincaré
  gradient-flow identity, global Riccati ODE solution on $\Omega_+$, unique equilibrium, and
  Lyapunov dissipation of the paper's explicit metriplectic vector field $(z, S)$.

---

### 5. Section 5, Theorem `tho3` (`Manuscript1.tex:950-952, 1008, 1020-1037, 1075`): Signs, Level-Set Identification & Equilibrium Point

- **Compiled statements**:
  1. States (`Manuscript1.tex:950`) that the level sets of $J$ "(or equivalently, the level sets of
     the quadratic Casimir Hamiltonian $H(z,\bar{z}) = -2$)" define $\mathcal{F}_L$.
  2. Proof line `1008` writes $\{J_1, J_2\} = 2J_3$.
  3. Proof lines `1027-1037` invert $J(z) = \xi$ as $x = \xi_2/(\xi_3 - \xi_1)$,
     $y = 2/(\xi_3 - \xi_1)$ under $\xi_3 - \xi_1 > 0$.
  4. Part 2 (`Manuscript1.tex:951`) states that $X_S = (z, S)$ is "strictly transverse to the
     Libermann foliation $\mathcal{F}_L$" on $\mathbb{H}$.
- **Discrepancies**:
  1. Because $J$ is injective on $\mathbb{H}$, its fibers $J^{-1}(\{\xi\})$ are singletons
     (rank-$0$ point foliation), whereas $H^{-1}(\{-2\}) = \mathbb{H}$ is a single rank-$2$ leaf.
     - Counterexample: `Papers.arxiv_2609_30976.preimage_upperHalfPlaneMomentMap_I_ne_casimir_preimage`.
  2. With the paper's symplectic form $\omega = \frac{-2i}{(z-\bar{z})^2} dz \wedge d\bar{z}$ and
     basis brackets $[\alpha_1, \alpha_2] = -2\alpha_3$, the Poisson bracket is
     $\{J_1, J_2\} = -2J_3$ (opposite sign).
     - Counterexample: `Papers.arxiv_2609_30976.poissonBracket_momentCoord₁_momentCoord₂_ne_two_mul`.
  3. Since $J_1 + J_3 = -2/y < 0$ and $J_2 = -2x/y$, the exact inverse on the lower hyperboloid
     sheet is $x = \xi_2 / (\xi_1 + \xi_3)$, $y = -2 / (\xi_1 + \xi_3)$ under $\xi_1 + \xi_3 < 0$;
     the printed formula fails at $z = 1 + i$.
     - Counterexample: `Papers.arxiv_2609_30976.inversion_formula_erratum_counterexample`.
  4. For every $\beta \in \Omega$, $X_S(\beta, z)$ vanishes at the unique equilibrium
     $z_{\mathrm{eq}}(\beta) = \frac{\beta_2}{\beta_1 - \beta_3} + i\frac{\sqrt{q}}{|\beta_1 - \beta_3|} \in \mathbb{H}$
     (for example $z = i$ when $\beta = \pm \alpha_1$), so $X_S$ is not transverse to the point
     foliation at $z_{\mathrm{eq}}(\beta)$.
     - Counterexample: `Papers.arxiv_2609_30976.libermann_transversality_erratum_counterexample`.
- **Sharp repairs**: Both foliations (`poincarePointFoliation` of rank $0$ and
  `poincareFullFoliation` of rank $2$) are proved to be regular Libermann foliations with the
  exact coadjoint orbit identification in
  `Papers.arxiv_2609_30976.poincareHalfPlane_libermann_and_coadjointOrbit`, and exact
  transversality on $\mathbb{H} \setminus \{z_{\mathrm{eq}}(\beta)\}$ is proved in
  `Papers.arxiv_2609_30976.metriplecticVectorField_transverse_libermann`.

---

### 6. Section 6, Theorem `thm:berezin_koszul` (`Manuscript1.tex:1094-1117, 1287-1308`)

- **Compiled statement**: Parameterizes the para-Kähler structure on $\mathbb{H}$ with
  $J(\partial_x) = -\partial_x$, $J(\partial_y) = \partial_y$,
  $\bar{\partial}_{\mathcal{F}_2} f = \frac{\partial f}{\partial x}\,dx$, and defines
  $$\mathcal{H}_k(M) = \left\{ f \in C^\infty(M, \mathbb{C}) \;\middle|\; \bar{\partial}_{\mathcal{F}_2} f = 0,\; \int_{\mathbb{H}} |f(z)|^2 e^{-k\Phi(J(z,\bar{z}))} \omega^n < \infty \right\}$$
  (`Manuscript1.tex:1098-1101`), claiming (1) that $\mathcal{H}_k(M)$ is a canonical Bergman-type
  Hilbert space of para-holomorphic functions, and (2) that its diagonal reproducing kernel
  satisfies $K_k(z,\bar{z}) = (k/(2\pi))^n \det(\mathrm{Hess}\,\Phi)^{-1/2}(1 + \mathcal{O}(k^{-1}))$
  (`Manuscript1.tex:1111-1115`, derived via the Gaussian integral Equations (32)–(33) at
  `Manuscript1.tex:1287-1297`).
- **Irreparable refutation of the literal theorem**:
  1. **Trivial Hilbert space $\mathcal{H}_k(\mathbb{H}) = \{0\}$**: Every smooth para-holomorphic
     function ($\partial_x f = 0$) depends only on $y = \operatorname{Im}(z)$
     (`Papers.arxiv_2609_30976.isParaHolomorphic_iff_indep_re`). Simultaneously, the Casimir
     identity $J_1^2 - J_2^2 - J_3^2 \equiv 4$ forces the Koszul potential $\Phi(J(z,\bar{z}))$
     and hence the weight $e^{-k\Phi(J(z,\bar{z}))}$ to be a strictly positive **constant** on
     $\mathbb{H}$ (`Papers.arxiv_2609_30976.berezinWeight_eq_const`). Therefore, for any nonzero
     smooth $f$ with $\partial_x f = 0$, the integral $\int_{\mathbb{H}} |f(z)|^2 e^{-k\Phi(J(z))} d\lambda(z)$
     diverges over $x \in \mathbb{R}$, so $\mathcal{H}_k(\mathbb{H}) = \{0\}$.
     - Public disproofs (standard Lean axioms only):
       `Papers.arxiv_2609_30976.berezinParaHilbert_eq_zero`,
       `Papers.arxiv_2609_30976.not_exists_nonzero_inBerezinParaHilbert`.
     - Standing-hypothesis non-vacuity witness:
       `Papers.arxiv_2609_30976.standingHypotheses_berezin_inhabited`.
  2. **Zero reproducing kernel**: Because $\mathcal{H}_k(\mathbb{H}) = \{0\}$, any orthonormal
     family $\{\psi_m\}$ in $\mathcal{H}_k(\mathbb{H})$ has diagonal kernel
     $K_k(z,\bar{z}) = \sum_m |\psi_m(z)|^2 = 0$, contradicting any positive asymptotic of the form
     $(k/(2\pi))^n c (1 + \mathcal{O}(k^{-1}))$ with $c > 0$.
     - Public disproofs: `Papers.arxiv_2609_30976.berezinReproducingKernel_eq_zero`,
       `Papers.arxiv_2609_30976.not_berezin_reproducing_kernel_asymptotic`.
  3. **Determinant sign & Gaussian exponent inversion in Equations (32)–(33)**: On $\Omega$,
     $\det(\mathrm{Hess}\,\Phi(\beta)) < 0$ (`Papers.arxiv_2609_30976.koszulHessianMatrix_det_lt_zero`).
     For the positive-definite Fisher–Souriau metric $I_+(\beta) = -\mathrm{Hess}\,\Phi(\beta)$,
     the exact 3D Gaussian normalization integral is
     $$\int_{\mathbb{R}^3} \exp\!\left(-\frac{k}{2} v^T I_+(\beta) v\right) dv = \left(\frac{2\pi}{k}\right)^{3/2} (\det I_+(\beta))^{-1/2}$$
     (`Papers.arxiv_2609_30976.fisherSouriau_gaussian_integral`), whose reciprocal carries
     $(\det I_+(\beta))^{+1/2}$ rather than $(\det I_+(\beta))^{-1/2}$
     (`Papers.arxiv_2609_30976.fisherSouriau_gaussian_integral_inv_closedForm`). Both printed
     exponents in Equations (32) and (33) are refuted at $\beta = -2\alpha_1 \in \Omega_-$
     ($\det I_+(\beta) = 9/64 \neq 1$) in
     `Papers.arxiv_2609_30976.fisherSouriau_gaussian_integral_ne_claimed_eq32` and
     `Papers.arxiv_2609_30976.fisherSouriau_gaussian_integral_inv_ne_claimed_eq33`.
- **Sound parts formalized**: The para-Kähler and bi-Lagrangian structure on $(\mathbb{H}, \omega)$
  (`isParaKahler_poincare`, `isBiLagrangian_poincare`), the characterization of para-holomorphic
  functions (`isParaHolomorphic_iff_indep_re`), the second-order Taylor expansion of $\Phi$
  (`koszulPotential_taylor_secondOrder`), and the exact 3D Fisher–Souriau Gaussian normalization
  (`fisherSouriau_gaussian_normalization`) are all proved in full. Section 7
  (`thm:kostant_bilagrangian`) does not depend on Section 6 and is formalized in full in
  `KostantQuantization.lean`.
