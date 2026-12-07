# Modeling and Control for Distributed Measurements of the Earth's Energy Imbalance (`arXiv:2604.21024`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply strictly to compiled LaTeX in `main.tex` (`arXiv:2604.21024`).

### 1. Missing Tidal Quadrupole Term in Third-Body Acceleration

- **Source location**: `Sections/2_dynamics.tex`, Subsection *Third Body Accelerations*, lines 114–117 (`arXiv:2604.21024`).
- **Note**: The compiled equation prints
  $$\ddot{\mathbf{r}}_{\mathrm{body}} = -\frac{\mu}{s^3}\mathbf{r}$$
  as the perturbing acceleration due to a third body at geocentric position $\mathbf{s}$ ($s = \|\mathbf{s}\|$). In both exact differential two-body Newtonian gravitation
  $$\ddot{\mathbf{r}}_{\mathrm{body}} = -\mu_k \left( \frac{\mathbf{r} - \mathbf{s}}{\|\mathbf{r} - \mathbf{s}\|^3} + \frac{\mathbf{s}}{\|\mathbf{s}\|^3} \right)$$
  and its first-order tidal quadrupole expansion for $\|\mathbf{r}\| \ll \|\mathbf{s}\|$ (with $\hat{\mathbf{s}} = \mathbf{s}/\|\mathbf{s}\|$),
  $$\ddot{\mathbf{r}}_{\mathrm{tidal}} = -\frac{\mu_k}{\|\mathbf{s}\|^3}\left(\mathbf{r} - 3(\mathbf{r}\cdot\hat{\mathbf{s}})\hat{\mathbf{s}}\right),$$
  the radial stretching quadrupole term $+3\frac{\mu_k}{\|\mathbf{s}\|^3}(\mathbf{r}\cdot\hat{\mathbf{s}})\hat{\mathbf{s}}$ is omitted. Along the Earth–perturber line $\mathbf{r} = c\,\mathbf{s}$ ($c \ne 0$, $\mu_k > 0$), the physical tidal term equals $+2\frac{\mu_k}{\|\mathbf{s}\|^3}\mathbf{r}$ (pointing outward along $\mathbf{r}$), whereas the printed expression $-\frac{\mu_k}{\|\mathbf{s}\|^3}\mathbf{r}$ has the opposite sign and half the magnitude.
- **Lean counterexample & amended statements (`Papers/arxiv_2604_21024/OrbitalDynamics.lean`)**:
  - `thirdBodyAccel` and `thirdBodyTidalAccel` define the exact and first-order tidal expressions; `printedThirdBodyAccel` records the printed formula.
  - `printedThirdBodyAccel_ne_thirdBodyAccel_witness` proves `printedThirdBodyAccel 1 (Real.sqrt (![2, 0, 0] ⬝ᵥ ![2, 0, 0])) ![1, 0, 0] ≠ thirdBodyAccel 1 ![1, 0, 0] ![2, 0, 0]` (`![-(1 / 8), 0, 0]` vs `![3 / 4, 0, 0]`).
  - `printedThirdBodyAccel_ne_thirdBodyTidalAccel_radial` proves inequality for all $\mu_k > 0$, $c \neq 0$, and $\mathbf{s} \neq 0$.

### 2. Missing Normalization of $\mathbf{r}$ in Gravity-Gradient Torque

- **Source location**: `Sections/2b_attitude.tex`, Subsection *Gravity Gradient Torque*, line 20 (`arXiv:2604.21024`).
- **Note**: The compiled equation prints
  $$\sigma_{\mathrm{grav}} = 3\frac{\mu}{r^3}\,\mathbf{r} \times \left[[J_B]\mathbf{r}\right].$$
  In rigid-body orbital mechanics, the two copies of $\mathbf{r}$ in the cross product must be unit radial vectors $\hat{\mathbf{r}} = \mathbf{r}/r$, giving the dimensionally consistent physical torque
  $$\sigma_{\mathrm{grav}} = 3\frac{\mu}{r^3}\,\hat{\mathbf{r}} \times \left[[J_B]\hat{\mathbf{r}}\right] = 3\frac{\mu}{r^5}\,\mathbf{r} \times \left[[J_B]\mathbf{r}\right].$$
  Using unnormalized $\mathbf{r}$ multiplies the true torque by $\|\mathbf{r}\|^2$ (for a LEO spacecraft at $r = 7{,}000\text{ km}$, inflating the torque by $4.9 \times 10^{13}\text{ m}^2$).
- **Lean counterexample & amended statements (`Papers/arxiv_2604_21024/AttitudeAndFacets.lean`)**:
  - `gravityGradientTorque` defines the physical $3\mu r^{-5}(\mathbf{r} \times J_B\mathbf{r})$ torque (`gravityGradientTorque_eq_unit` recovers the unit-vector form), while `printedGravityGradientTorque` defines the printed expression.
  - `printedGravityGradientTorque_eq_normSq_smul` proves the exact factor $(r \cdot r)$ ratio; `printedGravityGradientTorque_ne_gravityGradientTorque_witness` instantiates the discrepancy at LEO radius `![4200000, 5600000, 0]` (`7000 km > R_E`) using `earthCelestialParams` and `section4Spacecraft`.

### 3. Linear Specular Cosine Power in Multi-Facet Radiation Forces

- **Source location**: `Sections/2c_facet.tex`, lines 13 and 16 (`arXiv:2604.21024`).
- **Note**: The compiled multi-facet solar and Earth-albedo force equations write
  $$\mathbf{F}_j^\odot = -P_\odot A_j \left[(1 - \rho_j)\cos\theta_j\,\mathbf{r}_\odot + 2\rho_j \cos\theta_j\,\mathbf{n}_j\right]\mathbb{I}_{\{\cos\theta_j > 0\}}$$
  (and analogously for $\mathbf{F}_j^\oplus$), placing $\cos\theta_j$ linearly rather than quadratically in the specular normal reflection term $2\rho_j \cos^2\theta_j\,\mathbf{n}_j$ (compare Section 2.2.3, `eq:srp`, where solar radiation pressure carries the physical $\cos\theta\,\cdot\, 2\epsilon\cos\theta\,\mathbf{n} = 2\epsilon\cos^2\theta\,\mathbf{n}$ dependence). Integrating the quadratic law over a sphere of radius $R$ gives the classical reflectivity-invariant net force $-\pi R^2 P_\odot\,\mathbf{e}_\odot$, whereas integrating the printed linear law gives $-\pi R^2 P_\odot (1 + \rho / 3)\,\mathbf{e}_\odot$ (overestimating the force by a factor of $4/3$ for a perfectly specular sphere $\rho = 1$).
- **Lean counterexamples & amended statements (`Papers/arxiv_2604_21024/AttitudeAndFacets.lean`)**:
  - `facetSolarForce` and `facetAlbedoForce` formalize the quadratic specular cosine law; `printedFacetSolarForce` and `printedFacetAlbedoForce` formalize the printed formulas.
  - `octahedronFacet_solarForce_ne_printed_witness` witnesses the facet-level discrepancy on `octahedronFacet 1 1 1` (a physically admissible face of `section4Octahedron`).
  - `sphericalIntegral_printed_vs_quadratic_specular` proves both exact spherical surface integrals over `Geometry.Sphere.sphericalSurfaceIntegral` and their strict separation for $R, P_\odot, \rho > 0$.

### 4. Control Vector Dimension in Section 3.1

- **Source location**: `Sections/3_control.tex`, Subsection *Convex Optimization*, lines 13 vs 19–20 (`arXiv:2604.21024`).
- **Note**: Line 13 introduces the follower control input as $\mathbf{u}_i(t) \in \mathbb{R}^6$, whereas lines 19–20 explicitly define the three-component control vector $\mathbf{u}_i(t) = [u_x, u_y, u_z]_i^\mathsf{T} \in \mathbb{R}^3$. No real linear isomorphism exists between $\mathbb{R}^3$ and $\mathbb{R}^6$ (`control_dim_fin3_ne_fin6`, `not_nonempty_linearEquiv_fin3_fin6` in `Papers/arxiv_2604_21024/ControlAndActuators.lean`), so the formalization models the follower control input on `EuclideanSpace ℝ (Fin 3)` matching lines 19–20.

### Formalization Alignment Notes (Minor Notational Items)

- **Incidence direction symbols (`Sections/2c_facet.tex`, line 18)**: The text defines $\mathbf{r}_\odot, \mathbf{r}_\oplus$ on line 7 and writes $\mathbf{s}_\odot, \mathbf{s}_\oplus$ in the incidence-angle formulas $\theta_j = \arccos(\mathbf{n}_j^\top \mathbf{s}_\odot)$ and $\phi_j = \arccos(\mathbf{n}_j^\top \mathbf{s}_\oplus)$ on line 18 (`cos_arccos_incidence` in `Papers/arxiv_2604_21024/AttitudeAndFacets.lean`).
- **Collision-avoidance norm (`Sections/3_control.tex`, lines 30 vs 33)**: The optimization display on line 30 writes the full-state separation $\|\mathbf{x}_i(t) - \mathbf{x}_L(t)\|_2 \ge R_{\mathrm{col}}$, while the prose on line 33 refers to spatial position separation; `IsFeasibleFollowerTrajectory` matches the full-state norm on `EuclideanSpace ℝ (Fin 13)` as written in the display constraint (`Papers/arxiv_2604_21024/ControlAndActuators.lean`).

## Source & Attribution

- **Title**: *Modeling and Control for Distributed Measurements of the Earth's Energy Imbalance*
- **Author(s)**: Rayan Mazouz, Marco Quadrelli, Rashied Amini, Maria Hakuba, Charles Reynerson, David Wiese
- **Copyright**: Copyright © 2026 Rayan Mazouz, Marco Quadrelli, Rashied Amini, Maria Hakuba, Charles Reynerson, David Wiese (retained under CC BY 4.0). Additional source acknowledgment in `main.tex`: Copyright © 2025 California Institute of Technology (Government sponsorship acknowledged; work carried out at the Jet Propulsion Laboratory, California Institute of Technology, under a contract with NASA).
- **Source**: https://arxiv.org/abs/2604.21024 (`arXiv:2604.21024v1`); arXiv math.DS (2026-04-22; no `vN` revision tag recorded in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical mathematical models, equations, conservation laws, actuator characterizations, and multi-facet/spherical radiation results in compiled `main.tex` (`arXiv:2604.21024`, publication date `2026-04-22`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Verified analytical scope**:
  - ECI, LVLH, and body `SO(3)` coordinate frames, perturbed and Keplerian two-body dynamics, angular-momentum and Kepler energy conservation.
  - Spherical harmonic geopotential expansion (via `Real.assocLegendre` and `gradient`), monopole reduction, termwise gradient convergence, and exact `J₂` gradient formulas.
  - Atmospheric drag dissipation and norm identities, solar radiation pressure with shadow function `η ∈ [0, 1]`, exact vs first-order tidal third-body accelerations, Earth-tide harmonic shifts, Schwarzschild post-Newtonian relativistic corrections, Knocke zonal albedo/emissivity models (`Polynomial.legendre`), and blackbody exitance `M_b = E_s / 4`.
  - Forced Euler rigid-body attitude dynamics, scalar-last quaternion kinematics bridged to `ℍ[ℝ]` and `SO(3)`, gravity-gradient and center-of-pressure disturbance torques, multi-facet radiation forces/torques with closed-polyhedron flux cancellation, and spherical integration of quadratic vs linear specular laws.
  - `13`-dimensional follower optimal control formulation with Mangasarian–Pontryagin sufficiency, magnetorquer uncontrollability along `B` and geomagnetic dipole bounds, PD magnetic attitude control, reaction-wheel angular-momentum conservation, and concrete Section 4 LEO witnesses (`50` kg, `1` m asymmetric spacecraft, closed octahedral mesh).
- **Outside formalization scope**:
  - Empirical tables and numerical solvers cited in the paper (Jacchia–Roberts upper-atmosphere density tables, Chebyshev solar-system ephemeris fits, explicit solid-Earth/ocean tidal shift coefficients) and Section 4 numerical simulation plots (figure PDFs referenced in TeX are not present in the source tarball).
  - `Sections/2d_verification.tex`, which is commented out (`% \input{Sections/2d_verification}`) in `main.tex`.
- **Statement discrepancies**: Four mathematical discrepancies identified in the compiled `arXiv:2604.21024` TeX (plus minor symbol alignment notes) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Key formalized contents |
|:--- |:--- |:--- |
| Shared types, §2b quaternions, §4 parameters | [`Defs.lean`](Papers/arxiv_2604_21024/Defs.lean) | `SurfaceFacet`, `SpacecraftParams`, `CelestialParams`, `GeomagneticDipole`, `ReactionWheel`, `EarthAlbedoElement`, `AlbedoZonalCoeffs`, `scalarLastQuatEquiv`, `scalarLastKinematicMatrix`, `section4Spacecraft`, `section4Octahedron`, `earthCelestialParams`, `earthGeomagneticDipole`, `section4ReactionWheel`, `knockeAlbedoCoeffs` |
| §2.1–2.2 (`Sections/2_dynamics.tex`) | [`OrbitalDynamics.lean`](Papers/arxiv_2604_21024/OrbitalDynamics.lean) | `bodyRelLVLHRotation`, `IsPerturbedTwoBodyOrbit`, `IsKeplerTwoBodyOrbit`, `geopotential`, `geopotential_acceleration_eq_gradient`, `hasGradientAt_j2PotentialKernel`, `dragAccel`, `srpAccel`, `thirdBodyAccel`, `thirdBodyTidalAccel`, `printedThirdBodyAccel`, `tidalShiftedGeopotential`, `relativisticAccel`, `earthAlbedoElementAccel`, `blackbody_exitance_eq_solarIrradiance_div_four` |
| §2b–2c (`Sections/2b_attitude.tex`, `Sections/2c_facet.tex`) | [`AttitudeAndFacets.lean`](Papers/arxiv_2604_21024/AttitudeAndFacets.lean) | `IsForcedEulerAttitude`, `IsScalarLastQuatKinematics`, `gravityGradientTorque`, `printedGravityGradientTorque`, `cpTorque`, `facetSolarForce`, `facetAlbedoForce`, `totalRadiationForce`, `totalRadiationTorque`, `totalUniformPressureForce_eq_zero_of_isClosedPolyhedron`, `sphericalIntegral_printed_vs_quadratic_specular` |
| §3–4 (`Sections/3_control.tex`, `Sections/4_experiments.tex`) | [`ControlAndActuators.lean`](Papers/arxiv_2604_21024/ControlAndActuators.lean) | `statePos`/`stateVel`/`stateQuat`/`stateOmega`, `packState`, `controlAffineDynamics`, `IsFeasibleFollowerTrajectory`, `follower_bolzaCost_le_of_pontryagin`, `magnetorquerTorque`, `finrank_magnetorquerTorque_range`, `dipoleFieldVec`, `magneticPDMoment`, `IsReactionWheelKinematics`, `reactionWheel_totalMomentum_spatial_conserved`, `section4_joint_intended_domain_witness` |
| Paper umbrella | [`../arxiv-2604.21024.lean`](Papers/arxiv_2604_21024/) | Re-exports all four paper modules (`Papers.arxiv_2604_21024`) |
