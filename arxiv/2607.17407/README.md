# Fouling Maps and Polynomial First Integrals from Symmetric Tensor Fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Fouling maps and polynomial first integrals from symmetric tensor fields*
by Rafael Azuaje, Juan Carlos Marrero, and Edith Padrón (`arXiv:2607.17407v2`).

## Formalization Notes

This section records verified minor sign, scaling, and metric-factor slips in
`ReebCosy.tex` (`arXiv:2607.17407v2`, Rafael Azuaje, Juan Carlos
Marrero, and Edith Padrón, *Fouling maps and polynomial first integrals from symmetric tensor
fields*). Every item below is a repairable slip: we prove a public standard-Lean-axioms
counterexample to the literal printed expression, prove the sharp amended statement, and prove
all downstream results using the amended formulation.

---

### 1. Section 2 & Section 4 (Coordinate-Free General Theory)

### 1.1 Extra `(k!)⁻¹` factor in polarization formulas (`ReebCosy.tex`, lines 233–238 & 551–556)
- **Location**: Equations `(2.3)` (`ReebCosy.tex:233–238`) and `(4.9)`
  (`ReebCosy.tex:551–556`).
- **Issue**: Because `T^{\mathrm{hom}}(\alpha) = (k!)^{-1} T(\alpha, \dots, \alpha)` and
  `\Psi_T` already include the `(k!)^{-1}` factor, the polarization sum
  `\sum_{\emptyset \ne S \subseteq \{1,\dots,k\}} (-1)^{k - |S|} T^{\mathrm{hom}}(\sum_{j\in S}\alpha_j)`
  already recovers `T(\alpha_1, \dots, \alpha_k)` without an additional outer `(k!)^{-1}`.
- **Counterexample**: `Papers.arxiv_2607_17407.polarization_extra_factorial_counterexample`
  (`HomogeneousTensors.lean`), exhibiting a symmetric `(2, 0)`-tensor on `ℝ` where the outer
  `(2!)^{-1}` produces `1/2 ≠ 1`.
- **Formalization**: `Papers.arxiv_2607_17407.polarize_hom_nonempty_eq`,
  `Papers.arxiv_2607_17407.polarize_bundleMapOfTensor_nonempty_eq`.

### 1.2 Sign in Proposition 2.1(a) (`ReebCosy.tex:250`)
- **Location**: Proposition 2.1(a) (`ReebCosy.tex:250`).
- **Issue**: Under the paper's conventions `i_{X_H} \omega_Q = dH` and `\omega_Q = -d\Theta_Q = dq^i \wedge dp_i`,
  one has `X_{f \circ \pi_Q} = -(\partial_{q^m} f) \partial_{p_m}`, so
  `X_{f \circ \pi_Q}(T^{\mathrm{hom}}) = -(i_{df} T)^{\mathrm{hom}}` rather than `+(i_{df} T)^{\mathrm{hom}}`.
- **Counterexample**: `Papers.arxiv_2607_17407.prop_2_1_a_paper_sign_counterexample`
  (`HomogeneousTensors.lean`), on `Q = ℝ` with `f(q) = q` and `T = \partial_q`, giving `-1 ≠ +1`.
- **Formalization**: `Papers.arxiv_2607_17407.mvfderiv_hom_hamiltonianSection_basicFunction_succ`.

### 1.3 Sign in Proposition 4.4(ii) (`ReebCosy.tex:638`)
- **Location**: Proposition 4.4(ii) (`ReebCosy.tex:638`).
- **Issue**: Under `i_{X_H} \omega_Q = dH`,
  `d(i_{X_H} \omega_{T_0})(X_{f \circ \pi_Q}, X_{Y^\ell}) = -(i_{\flat Y} R_{T_0})(f) \circ \pi_Q`,
  opposite in sign to the printed RHS `+(i_{\flat Y} R_{T_0})(f) \circ \pi_Q`.
- **Counterexample**: `Papers.arxiv_2607_17407.prop_4_4_ii_paper_sign_counterexample`
  (`MechanicalVectorField.lean`), on `(ℝ², dx² + dy²)`, giving `-1 ≠ +1`.
- **Formalization**: `Papers.arxiv_2607_17407.mextDeriv_interior_ofVectorField_basic_linear`.
  The vanishing criterion `R_{T_0} = 0` in Corollary 4.5 is unaffected.

### 1.4 Sign in Proposition 4.6(a) and Proposition 4.8(ii) (`ReebCosy.tex:727, 761`)
- **Location**: Proposition 4.6(a) (`ReebCosy.tex:727`) and Proposition 4.8(ii)
  (`ReebCosy.tex:761`).
- **Issue**: Propagating the minus sign from Proposition 2.1(a):
  - `\omega_{T_k}(X_H, X_{f \circ \pi_Q}) = -k (i_{df} T_k)^{\mathrm{hom}} = k X_{f \circ \pi_Q}(T_k^{\mathrm{hom}})`;
  - `d(i_{X_H} \omega_{T_k})(X_{f \circ \pi_Q}, X_{Y^\ell}) = +(i_{df} i_{\flat Y} R_{T_k})^{\mathrm{hom}} - (i_{dV} i_{df} i_{\flat Y} T_k)^{\mathrm{hom}}`
    (opposite signs to the printed display at line 761).
- **Counterexample**: `Papers.arxiv_2607_17407.prop_4_8_ii_paper_sign_counterexample`
  (`MechanicalHigherDegree.lean`), on `(ℝ, dx²)` with `V(x) = x² / 2`, giving `-1 ≠ +1`.
- **Formalization**: `Papers.arxiv_2607_17407.eval₂_pulledBackSymplecticForm_basic`,
  `Papers.arxiv_2607_17407.mextDeriv_interior_bundleMapOfTensor_basic_linear_one`, and
  `Papers.arxiv_2607_17407.mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le`.
  The sign of `R_{T_k} = i_{dV} T_{k+2}` in Theorem 4.12 is unaffected because both terms flip sign together.

---

### 2. Section 6 (Two-Sphere `uS2 ⊂ S²` with Round Metric `dθ² + sin² θ dφ²`)

### 2.1 Omitted `sin² θ` factor on `B₀` in `P_φ` (`ReebCosy.tex:1463, 1466, 1489, 1493`)
- **Location**: Example 6.1 (`ReebCosy.tex:1463, 1466`) and Example 6.2 (`ReebCosy.tex:1489, 1493`).
- **Issue**: For `T_0 = A_0 \partial_\theta + B_0 \partial_\phi` on `(S², d\theta² + \sin² \theta \, d\phi²)`,
  `\flat(T_0) = A_0 d\theta + B_0 \sin² \theta \, d\phi`, so `\Psi_{T_0}(\theta, \phi, p_\theta, p_\phi) = (\theta, \phi, A_0, \sin² \theta \, B_0)`
  and `d(\flat(T_0)) = 0` is `\partial_\phi A_0 - \sin² \theta \, \partial_\theta B_0 - B_0 \sin(2\theta) = 0` (Section 6.1, `ReebCosy.tex:1286`).
  Lines 1463 and 1489 print `P_\phi = B_0 + \dots` (omitting `\sin² \theta` on `B_0`) alongside the
  closedness condition `d(\flat(T_0)) = 0` at lines 1466 and 1493.
- **Counterexample**: `Papers.arxiv_2607_17407.erratum_sec6_Pphi_sinSq_L1463_L1489`
  (`TwoSphereExample62.lean`), taking `A_0 = 0`, `B_0 = \csc² \theta`: this satisfies `d(\flat(T_0)) = 0`
  globally on `uS2`, yet the literal printed maps (`ex61SharpMap` and `ex62Map`) fail to be
  fouling maps for every `a_1, a_3 ∈ ℝ`, while restoring `\sin² \theta` on `B_0` (`ex61Map` and
  `ex62VecMap`) yields fouling maps for all `a_1, a_3 ∈ ℝ`.
- **Formalization**: Both the vector-field convention (`ex61Map`, `ex62VecMap`, characterized by
  `d(\flat(T_0)) = 0`) and the 1-form convention (`ex61SharpMap`, `ex62Map`, characterized by
  `\partial_\theta B_0 - \partial_\phi A_0 = 0`) and their trace invariants are formalized on
  `uS2` in `TwoSphereExamples.lean` and `TwoSphereExample62.lean`, and lifted globally across both
  poles to `(S², gS2Global)` and `T* S²` in `TwoSphereGlobal.lean`,
  `TwoSphereGlobalSystems.lean`, and `TwoSphereGlobalExamples.lean`.

---

### 3. Section 7 (Riemannian Manifold with a Liouville Metric)

### 3.1 Omitted `u / 2` metric factor on `(A₀, B₀)` in `(P_u, P_v)` (`ReebCosy.tex:1581–1585`)
- **Location**: Section 7 (`ReebCosy.tex:1581–1585`).
- **Issue**: On `(M', g_{M'})` with `g_{M'} = \frac{u}{2}(du^2 + dv^2)` and
  `T_0 = A_0 \partial_u + B_0 \partial_v`, `\flat(T_0) = \frac{u}{2}(A_0 du + B_0 dv)` is closed iff
  `B_0 + u(\partial_u B_0 - \partial_v A_0) = 0` (lines 1571–1574, 1585), and the degree-0 part of
  `\Psi_T` is `(\frac{u}{2} A_0, \frac{u}{2} B_0)`. Lines 1581–1582 write `P_u = A_0 + \dots`,
  `P_v = B_0 + \dots` (omitting the metric factor `u / 2`) alongside the vector-field closedness
  condition at line 1585.
- **Counterexample**: `Papers.arxiv_2607_17407.erratum_sec7_T0_L1581_L1585`
  (`LiouvilleExamples.lean`), with `A_0 = 0`, `B_0 = u⁻¹`: this satisfies
  `B_0 + u(\partial_u B_0 - \partial_v A_0) = 0` globally on `M'`, yet the literal printed map
  `liouvilleFoulingMap` is not a fouling map for any `a_1, a_3 ∈ ℝ`, while restoring `u / 2`
  (`liouvilleVecFoulingMap`) yields a fouling map for all `a_1, a_3 ∈ ℝ`.
- **Formalization**: `Papers.arxiv_2607_17407.isFoulingMap_liouvilleVecFoulingMap_iff` and
  `Papers.arxiv_2607_17407.isFoulingMap_liouvilleFoulingMap_iff` (`LiouvilleExamples.lean`).

### 3.2 Missing factor of `2` in `\mathrm{Tr}(L_{\Psi_T})` and `\mathrm{Tr}(L_{\Psi_T}^2)` (`ReebCosy.tex:1589–1593, 1596–1619`)
- **Location**: Section 7 (`ReebCosy.tex:1589–1593` and `ReebCosy.tex:1596–1619`).
- **Issue**: By Theorem 3.7 (`\mathrm{Tr}(L_\Psi^l) = 2 \mathrm{Tr}((D_p \Psi)^l)`), the printed
  `f_1 = a_1 + 4 a_3 H` and `f_2 = \frac{1}{2}(a_1 + 4 a_3 H)^2 + \dots` equal
  `\mathrm{Tr}(D_p \Psi_T)` and `\mathrm{Tr}((D_p \Psi_T)^2)` respectively, omitting the factor
  of `2` from `\mathrm{Tr}(L_{\Psi_T}^l)`.
- **Counterexamples**: `Papers.arxiv_2607_17407.erratum_sec7_f1_L1589` and
  `Papers.arxiv_2607_17407.erratum_sec7_f2_L1596` (`LiouvilleExamples.lean`).
- **Formalization**: `Papers.arxiv_2607_17407.trace_liouvilleFoulingMap_one`,
  `trace_liouvilleFoulingMap_two`, and functional independence
  `linearIndependent_mvfderiv_trace_liouvilleFoulingMap` / `linearIndependent_mvfderiv_liouville_f1_f2`
  (`LiouvilleExamples.lean`).

## Source & Attribution

- **Title**: *Fouling maps and polynomial first integrals from symmetric tensor fields*
- **Author(s)**: Rafael Azuaje, Juan Carlos Marrero, Edith Padrón
- **Copyright**: Copyright © 2026 Rafael Azuaje, Juan Carlos Marrero, Edith Padrón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17407 (`arXiv:2607.17407v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations live in `namespace Papers.arxiv_2607_17407`. The formalization uses canonical
differential-geometric and symplectic carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- `TauCeti.CotangentBundle I Q`, `CotangentBundle.liouvilleForm I Q`,
  `CotangentBundle.symplecticForm I Q`
- `TauCeti.SmoothForm`, `TauCeti.SmoothTwoForm`, `SmoothForm.lieDeriv`, `SmoothForm.interior`,
  `mextDerivₗ` (`PaperLib.Geometry.Manifold.CartanCalculus`)
- `SmoothTwoForm.hamiltonianVectorField`, `SmoothTwoForm.poissonBracket`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `g.flat`, `g.sharp`, `g.leviCivitaConnection`
- `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, `TauCeti.sphereRoundMetric` (global `S²` with
  analytic round metric), `Geometry.Sphere.colatUnitRadial`
  (`PaperLib.Geometry.Sphere.ColatitudeChart`), and open submanifolds
  `TopologicalSpace.Opens (ℝ × ℝ)`, `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`

Every compiled definition, lemma, proposition, theorem, corollary, remark, example, and appendix
computation of `ReebCosy.tex` (`arXiv:2607.17407v2`) is formalized with zero `sorry`s under
standard Lean axioms. Minor sign, scaling, and metric-factor slips in `ReebCosy.tex` are
documented in `## Formalization Notes`, each accompanied by a verified counterexample theorem and
sharp amended theorem.

## Module Map

| Module | Sections (`ReebCosy.tex`, v2) | Contents |
|---|---|---|
| `Defs.lean` | §§2–4 (lines 186–580) | `BundleMapOverId`, `IsSemiBasicOneForm`, `pulledBackLiouvilleForm`, `pulledBackSymplecticForm`, `IsFoulingMap`, `CotangentEndField`, `traceCotangentEnd`, `foulingOperator`, `kineticEnergy`, `mechanicalHamiltonian` |
| `FoulingMaps.lean` | §3 (lines 293–481) | Bijection `bundleMapSemiBasicLinearEquiv` (Prop. 3.1), basic/linear Hamiltonian brackets & spanning, Lie-invariance of trace (Lemma 3.6), trace powers `\mathrm{Tr}(L_\Psi^l) = 2\mathrm{Tr}((D_p\Psi)^l)` as first integrals (Thm. 3.7) |
| `DualFoulingOperator.lean` | §3 Remark 3.5 (lines 395–418) | Dual `(1, 1)`-tensor field `\mathcal{N}` (`dualFoulingOperator`), associated 2-form `\omega_{\mathcal{N}} = \omega_\Psi` (`dualFoulingTwoForm`), symplectic self-adjointness, `nijenhuisTorsion`, and explicit non-Nijenhuis witness (`exists_dualFoulingOperator_not_nijenhuis`) |
| `SymmetricTensors.lean` | §§2, 4 (lines 186–287, 488–754) | `ContravariantTensor`, `IsSymmetric`, `symmetrize`, `contractFirst`, `hom`, `bundleMapOfTensor`, `lieDerivTensor`, `covDerivTensor`, `totalCovDerivTensor`, `IsKillingTensor`, `vectorObstruction`, `foulingObstruction` |
| `HomogeneousTensors.lean` | §§2, 4 (lines 201–287, 524–565) | Homogeneity, polarization (`polarize_hom_nonempty_eq`, `polarize_bundleMapOfTensor_nonempty_eq`), Killing-tensor characterization of geodesic first integrals, Proposition 2.1 (`mvfderiv_hom_hamiltonianSection_*`), and Section 2/4 polarization & sign counterexamples |
| `MechanicalVectorField.lean` | §4.1 (lines 566–718) | Lemma 4.3 (`vectorObstruction_eq_mextDeriv_flat`), Proposition 4.4 (`mextDeriv_interior_ofVectorField_*`), Corollary 4.5 (`isFoulingMap_ofVectorField_iff_isClosed_flat`), and Prop. 4.4(ii) sign counterexample |
| `MechanicalHigherDegree.lean` | §4.2 & App. A (lines 721–795, 1636–1783) | Proposition 4.6 (`eval₂_pulledBackSymplecticForm_*`), Proposition 4.8 (`mextDeriv_interior_bundleMapOfTensor_*`), and Prop. 4.8(ii) sign counterexample |
| `MechanicalPolynomial.lean` | §§4.2–4.3 (lines 797–943) | Theorem 4.9 (`isFoulingMap_bundleMapOfTensor_of_two_le`, `isFoulingMap_bundleMapOfTensor_one`), Corollary 4.10 (`isFoulingMap_bundleMapOfTensor_kineticEnergy_iff`), Remark 4.11 (homogeneity & first integrals for `X_K`), Theorem 4.12 (`isFoulingMap_poly_iff`), Remark 4.13(a)–(b) (parity splitting & multinomial expansion of `L_{\Psi_T}^l`), Corollary 4.14 (`isFoulingMap_poly_kineticEnergy_tfae`) |
| `EuclideanPlane.lean` | §5 (lines 949–965) | Coordinate frame, coframe, partial derivatives, flat Levi-Civita calculus, and canonical symmetric tensor setup on `(E², dx² + dy²)` |
| `EuclideanPlaneBasis.lean` | §5 (lines 968–1221) | Tensor basis extensionality, coordinate formulas for `planeSymmTensor`, `foulingObstruction`, and `contractFirst` |
| `EuclideanPlaneSystems.lean` | §§5.1–5.3 (lines 968–1200) | Degree 0–3 fouling PDE systems (`isFoulingMap_plane_deg{0,1,2,3}_iff`) and obstruction tables `R_{T_1}`, `R_{T_2}`, `R_{T_3}` |
| `EuclideanPlaneExamples.lean` | §5 (lines 1019–1221) | Examples 5.1–5.4 (harmonic oscillator degrees 1–3, linear potential `V(x,y) = x`), trace first integrals, eigenvalues, and functional independence |
| `TwoSphere.lean` | §6 (lines 1227–1265) | Spherical chart `uS2 = (0, π) × ℝ ⊂ S²`, round metric `gS2 = dθ² + sin² θ dφ²`, Levi-Civita connection, Christoffel symbols, and mechanical Hamiltonian |
| `TwoSphereBasis.lean` | §§6.1–6.3 (lines 1268–1435) | Symmetric tensor basis `sphereSymmTensor`, covariant derivative basis formulas, and slice ODE solvers on `uS2` |
| `TwoSphereSystems.lean` | §§6.1–6.3 (lines 1268–1435) | Degree 0–3 obstruction characterizations (`foulingObstruction_sphereSymmTensor{1,2,3}_eq_zero_iff`) and polynomial fouling theorems (`isFoulingMap_S2_deg{0,1,3}_iff`) |
| `TwoSphereExamples.lean` | §6 (lines 1436–1477) | Fiberwise trace & vertical-derivative helpers on `T* uS2`, Example 6.1 (`V = sin² θ`) for general `(a₁, a₃)` (`ex61Map`, `ex61SharpMap`, `ex61GenF1`, `ex61GenF2`) as well as canonical/rescaled specializations, trace first integrals, and functional independence |
| `TwoSphereExample62.lean` | §6 (lines 1479–1524) | Example 6.2 (`V = 1 - sin² θ cos² φ`), `ex62Map` / `ex62VecMap`, trace first integrals, Killing vector field `J₁` identities (Eq. (6.25) and the ensuing identities in Example 6.2), functional independence on `ex62IndepLocus`, and Section 6 `P_φ` `sin² θ` counterexample (`erratum_sec6_Pphi_sinSq_L1463_L1489`) |
| `TwoSphereGlobal.lean` | §6 (lines 1227–1297) | Global unit sphere `(S², gS2Global)` via `Metric.sphere 0 1` & `TauCeti.sphereRoundMetric`, dense chart immersion `ιS2` (`dense_range_ι_S2`, `ι_S2_isLocalIsometry`), `pullbackTensorS2`, and Levi-Civita / obstruction naturality across the poles |
| `TwoSphereGlobalSystems.lean` | §§6.1–6.3 (lines 1298–1435) | Global `(S², gS2Global)` degree 0–3 obstruction vanishing (`foulingObstruction_S2_global_{two,three,four}_eq_zero_iff`) and polynomial fouling classifications (`isFoulingMap_S2_global_deg{0,1,2,3}_iff`) |
| `TwoSphereGlobalExamples.lean` | §6 (lines 1436–1524) | Global cotangent-bundle (`T* S²`) lifts of Examples 6.1 (`V = x₀² + x₁²`, `globalJ3`, `globalEx61Map`, `globalEx61F{1,2}`) and 6.2 (`V = x₁² + x₂²`, `globalJ1`, `globalEx62Map`, `globalEx62F{1,2}`), trace first integrals, and functional independence on `globalEx6{1,2}IndepLocus` |
| `LiouvilleManifold.lean` | §7 (lines 1534–1551) | `IsLiouvilleMetricForm`, `IsLocalLiouvilleMetric`, `liouvilleOpen`, `halfPlaneOpen`, coordinate diffeomorphism `Φ(x, y) = (x + y, x - y)`, pullback metric `g_M' = (u/2)(du² + dv²)`, and Christoffel symbols |
| `LiouvilleTensors.lean` | §7 (lines 1552–1575) | Symmetric tensor basis `halfPlaneSymmTensor`, covariant derivative formulas, and slice ODE integrators on `halfPlaneOpen` |
| `LiouvilleFouling.lean` | §7 (lines 1552–1575) | Degree 0–3 obstruction equations (`R_{T_3} = 0`, `R_{T_2} = 0`, `liouvilleT1`, `R_{T_0} = 0`) on `(halfPlaneOpen, g_M')` |
| `LiouvilleExamples.lean` | §7 (lines 1577–1620) | `liouvilleFoulingMap`, `liouvilleVecFoulingMap`, cotangent-lift transport to `T* liouvilleOpen`, trace first integrals `f₁`, `f₂`, functional independence on `liouvilleIndepOpenSet`, and Section 7 formalization notes counterexamples (`erratum_sec7_T0_L1581_L1585`, `erratum_sec7_f1_L1589`, `erratum_sec7_f2_L1596`) |
