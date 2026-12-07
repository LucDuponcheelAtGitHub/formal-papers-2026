# Formalization of `arXiv:2607.11449`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
- **Authors**: Vanshika Datta and C. Nahak (Department of Mathematics, IIT Kharagpur)
- **Source**: `arXiv:2607.11449v3` (`math.OC`, August 2026; source `main.tex`)
- **Namespace**: `Papers.arxiv_2607_11449`
- **Axioms**: standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with `0` `sorry`s and `0` custom axioms.

---

## Formalization Notes

Reference source: `main.tex` (Vanshika Datta and C. Nahak,
*Robust sensor coverage in the presence of spatial obstacles and exclusion zones*, `arXiv:2607.11449v3`,
August 2026).

All counterexamples and amended statements below are formalized on canonical Euclidean and
vector-space carriers under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

### 1. Uncoupled perturbation set and ambient dimension in the RRF formula (Section 2.1)

1. **Source location**: `main.tex`, Section 2.1, Eq. (2.2) (lines
   169–171) and Theorem 2.2 (Eq. (2.6), lines 202–208).
2. **Note**: Eq. (2.2) writes the uncertainty region as
   $U_i^\alpha = (\bar{a}_i, \bar{b}_i) + \alpha B_{n+1}$, while Theorem 2.2 (lines 202–208)
   states $\rho = \inf_{(a, b) \in H(\bar{a}, \bar{b})} \phi_Z(a, b)$ for a convex compact set
   $Z \subset \mathbb{R}^n$ containing $0_n$ in its interior, without setting the ambient dimension
   to $\mathbb{R}^{n+1}$ or specifying $\mathcal{U}_i^\alpha = \{(\bar{a}_i, \bar{b}_i)\} + \alpha Z$.
   When $Z \subset \mathbb{R}^{n+1}$ differs from the perturbation ball generating $\sigma^\alpha$
   (for instance, $U_i^\alpha = (\bar{a}_i, \bar{b}_i) + \alpha \overline{B}_2$ versus
   $Z = 2 \overline{B}_2$ on $x \le 1$, $-x \le 1$), the two quantities disagree ($1 \neq 1 / 2$).
3. **Lean counterexample** (`Papers/arxiv_2607_11449/RobustFeasibilityModel.lean`):
   `Papers.arxiv_2607_11449.erratum_rrf_uncoupled_Z_ne` proves that for the nominal feasible system
   $x \le 1, -x \le 1$ under unit Euclidean product ball perturbations and independent
   $Z = 2 \overline{B}_2$, all convexity, compactness, interior-origin, and feasibility hypotheses
   hold, yet `rrfOfLinearSystem U = 1` while `sInf (gauge Z '' hypographSet aBar bBar) = 1 / 2`.
4. **Amended statement** (`PaperLib/Optimization/LinearProgramming/RobustFeasibility.lean`,
   `Papers/arxiv_2607_11449/RobustFeasibilityModel.lean`):
   `LinearProgramming.radiusRobustFeas_eq_sInf_gauge` and `Papers.arxiv_2607_11449.rrf_exact_formula` prove the
   Chuong–Jeyakumar formula $\rho = \inf_{(a, b) \in H(\bar{a}, \bar{b})} \phi_Z(a, b)$ for any
   compact convex $Z \subset \mathbb{R}^n \times \mathbb{R}$ with $0 \in \mathrm{int}(Z)$ and
   coupled uncertainty regions $\mathcal{U}_i^\alpha = \{(\bar{a}_i, \bar{b}_i)\} + \alpha Z$.

---

### 2. Branch-cut behavior of the `atan2` sensing sector (Section 2.2)

1. **Source location**: `main.tex`, Section 2.2, Eq. (2.7) (lines 222–234).
2. **Note**: Eq. (2.7) defines $C_s(o_s)$ via the direct interval condition
   $\mathrm{atan2}(y - y_s, x - x_s) \in [o_s - \theta_H / 2, o_s + \theta_H / 2]$. Because
   $\mathrm{atan2}$ takes values in $(-\pi, \pi]$, points in the sector whose angle wraps across
   the $-\pi / \pi$ branch cut fail the raw interval membership (for example, when $o_s = \pi$ and
   $\theta_H = \pi / 2$, the point $s + (\cos(-3\pi / 4), \sin(-3\pi / 4))$ lies inside the sector
   at angle $-\pi / 4$ from $o_s$, yet $\mathrm{atan2} = -3\pi / 4 \notin [3\pi / 4, 5\pi / 4]$).
3. **Lean counterexample** (`Papers/arxiv_2607_11449/RobustFeasibilityModel.lean`):
   `Papers.arxiv_2607_11449.erratum_sensingArea_atan2_branchCut`.
4. **Amended statement** (`PaperLib/Geometry/Euclidean/AnnularSector.lean`,
   `Papers/arxiv_2607_11449/RobustFeasibilityModel.lean`):
   `Papers.arxiv_2607_11449.sensingRegion2D` models the sector rotation-invariantly via the inner-product cone
   condition $\|p - s\| \cos(\theta_H / 2) \le \langle \hat{u}(o_s), p - s \rangle$, and
   `Papers.arxiv_2607_11449.sensingRegion2D_eq_atan2` proves exact coincidence with Eq. (2.7) whenever $r_s > 0$,
   $\theta_H \ge 0$, and $[o_s - \theta_H / 2, o_s + \theta_H / 2] \subseteq (-\pi, \pi]$.

---

### 3. Global orientation interval applied to relative angular deviation (Section 3.2)

1. **Source location**: `main.tex`, Section 3.2, Eq. (3.3) (lines 320–325).
2. **Note**: Eq. (3.3) requires the relative angle
   $\delta = \arccos(\mathbf{o}_i \cdot \mathbf{r}_{ij} / \|\mathbf{r}_{ij}\|) \in [0, \pi]$
   between the unit orientation vector $\mathbf{o}_i$ and target vector $\mathbf{r}_{ij}$ to lie in
   $[o_i - \theta_i / 2, o_i + \theta_i / 2]$. Because $\delta$ already measures deviation relative
   to $\mathbf{o}_i$, an on-axis target $\mathbf{r}_{ij} = \mathbf{o}_i$ yields $\delta = 0$, which
   falls outside $[o_i - \theta_i / 2, o_i + \theta_i / 2]$ whenever $o_i > \theta_i / 2$ (e.g.
   $o_i = \pi$, $\theta_i^H = \pi / 3$). In addition, Eq. (3.3) writes two separate lines with
   horizontal/vertical superscripts $\cos^{-1}(\mathbf{o}_i \cdot \mathbf{r}_{ij} / \|\mathbf{r}_{ij}\|)^H$
   and $(\cdot)^V$ for $\theta_i^H$ and $\theta_i^V$ without specifying projection operators in
   $\mathbb{R}^3$.
3. **Lean counterexample** (`Papers/arxiv_2607_11449/CameraAndObstacleGeometry.lean`):
   `Papers.arxiv_2607_11449.erratum_eqn1_onAxis_false`.
4. **Amended statement** (`Papers/arxiv_2607_11449/CameraAndObstacleGeometry.lean`):
   `Papers.arxiv_2607_11449.coneAngleIndicator` and `Papers.arxiv_2607_11449.surveillanceIndicator_eq_one_iff` replace the
   shifted interval with the intrinsic 3D cone inequality $\delta \le \theta / 2$ (equivalently
   $\|\mathbf{r}_{ij}\| \cos(\theta / 2) \le \langle \mathbf{o}_i, \mathbf{r}_{ij} \rangle$).
   For the separate horizontal and vertical PTZ apertures, `Papers.arxiv_2607_11449.projPlaneVec`
   projects $\mathbf{r}_{ij}$ orthogonally onto the horizontal plane $\mathrm{span}\{\mathbf{o}, \mathbf{u}_H\}$
   and vertical plane $\mathrm{span}\{\mathbf{o}, \mathbf{u}_V\}$ (with orthonormal pan/tilt camera frame
   `PTZCamera.opticalAxis`, `PTZCamera.horizAxis`, `PTZCamera.vertAxis`),
   `Papers.arxiv_2607_11449.projConeAngleIndicator` evaluates the projected 2D cone inequality in each plane, and
   `Papers.arxiv_2607_11449.ptzSurveillanceIndicator` couples `cam.minRange`/`cam.maxRange`, both
   `cam.horizFOV` and `cam.vertFOV` projected cones (`ptzSurveillanceIndicator_eq_one_iff_frustum`), and `βReq`
   (strictly containing the inscribed circular cone via `ptzSurveillanceIndicator_eq_one_of_minCone`
   and `ptzSurveillanceIndicator_strict_frustum_witness`).

---

### 4. Sign discrepancy in horizontal sideline intersections $P_2$ and $P_3$ (Section 4.1)

1. **Source location**: `main.tex`, Section 4.1, Case 2 (Section 4.1.2, line 567)
   and Case 3 (Section 4.1.3, line 578).
2. **Note**: For a sensor at $(x_s, 0)$ and horizontal line $y = h > 0$, the ray at angle
   $\phi = \beta_s + \theta_s / 2 \in (0, \pi)$ intersects $y = h$ at
   $x = x_s + h / \tan(\beta_s + \theta_s / 2)$. Lines 567 and 578 instead write
   $x_s - h / \tan(\beta_s + \theta_s / 2)$. Whenever $\beta_s + \theta_s / 2 \in (\pi / 2, \pi)$
   (so $\tan(\beta_s + \theta_s / 2) < 0$), subtracting places $(P_2, h)$ and $(P_3, h)$ on the
   opposite side of $x_s$—coinciding with the right-sideline coordinate $P_5$ at $\beta_s = \pi / 2$
   and lying outside the sector entirely.
3. **Lean counterexamples** (`Papers/arxiv_2607_11449/SectorIntersectionsAndArcs.lean`):
   `Papers.arxiv_2607_11449.erratum_P2_P3_sign_counterexample` (Case 2 hypotheses at $\beta_s = \pi / 2$,
   $\theta_s = \pi / 3$) and `Papers.arxiv_2607_11449.erratum_P2_P3_notMem_annularSector` (Case 3 hypotheses at
   $\beta_s = 3\pi / 4$, $\theta_s = \pi / 6$).
4. **Amended statements** (`Papers/arxiv_2607_11449/SectorIntersectionsAndArcs.lean`):
   `Papers.arxiv_2607_11449.repairedInterP2`, `Papers.arxiv_2607_11449.repairedInterP3`,
   `Papers.arxiv_2607_11449.repairedInterP2_mem_sidelines_iff`, `Papers.arxiv_2607_11449.repairedInterP3_mem_sidelines_iff`,
   `Papers.arxiv_2607_11449.repairedInterP2_mem_sidelines_of_case2`, and
   `Papers.arxiv_2607_11449.repairedInterP3_mem_sidelines_of_case3` (where Case 2 and Case 5 make
   explicit the implicit inner-arc clearance condition
   $r_s \sin(\beta_s \pm \theta_s / 2) \le h$ required for the horizontal line $y = h$ to meet
   the corresponding sideline at distance at least $r_s$).

---

### 5. First-quadrant restriction on circular-arc coordinate intervals (Section 4.2)

1. **Source location**: `main.tex`, Section 4.2, Eqs. (4.3)–(4.4)
   (lines 649–688).
2. **Note**: Eqs. (4.3)–(4.4) characterize the inner and outer circular arcs by
   $d(s, p) = \rho$ together with
   $a_0 \in [\rho \cos(\beta_s + \theta_H / 2) + x_s, \rho \cos(\beta_s - \theta_H / 2) + x_s]$ and
   $b_0 \in [\rho \sin(\beta_s - \theta_H / 2) + y_s, \rho \sin(\beta_s + \theta_H / 2) + y_s]$.
   This holds only when $[\beta_s - \theta_H / 2, \beta_s + \theta_H / 2] \subseteq [0, \pi / 2]$,
   where $\cos$ is antitone and $\sin$ is monotone; outside the first quadrant (e.g.
   $\beta_s = \pi / 2$, $\theta_H = \pi / 2$), the arc point $(x_s, y_s + \rho)$ lies outside the
   stated $b_0$ interval.
3. **Lean counterexample** (`Papers/arxiv_2607_11449/SectorIntersectionsAndArcs.lean`):
   `Papers.arxiv_2607_11449.erratum_arc_coord_interval_counterexample`.
4. **Amended statements** (`Papers/arxiv_2607_11449/SectorIntersectionsAndArcs.lean`):
   `Papers.arxiv_2607_11449.mem_innerArc_iff_coords_of_first_quadrant` and
   `Papers.arxiv_2607_11449.mem_outerArc_iff_coords_of_first_quadrant` establish the exact characterization under
   $0 \le \beta_s - \theta_H / 2$ and $\beta_s + \theta_H / 2 \le \pi / 2$.

---

### 6. Single-backup RATS deactivation versus target $k$-coverage for $k \ge 2$ (Section 4.5)

1. **Source location**: `main.tex`, Section 4.5, Eq. (4.10) (lines
   798–801) and Algorithm 3 (RATS, lines 814–826).
2. **Note**: Eq. (4.10) imposes the target $k$-coverage condition
   $\sum_{i=1}^m z_i G_{ij} \ge k$, whereas Algorithm 3 puts sensor $s_i$ to sleep whenever every
   target monitored by $s_i$ is covered by *another active sensor* (checking at least $1$ backup
   rather than at least $k$ active backups). When $k = 2$ and two active sensors jointly cover a
   single target, Algorithm 3 deactivates one sensor and reduces active coverage multiplicity to
   $1 < 2$.
3. **Lean counterexample** (`Papers/arxiv_2607_11449/AlgorithmsAndScheduling.lean`):
   `Papers.arxiv_2607_11449.erratum_rats_kCoverage_counterexample`.
4. **Amended statements** (`Papers/arxiv_2607_11449/AlgorithmsAndScheduling.lean`):
   `Papers.arxiv_2607_11449.ratsSchedule_preserves_oneCoverage` proves exact $1$-coverage preservation for
   Algorithm 3 as written (plus private-target irredundancy
   `Papers.arxiv_2607_11449.ratsSchedule_active_has_private_target`), and `Papers.arxiv_2607_11449.ratsScheduleK` together with
   `Papers.arxiv_2607_11449.ratsScheduleK_preserves_kCoverage` repairs the deactivation criterion to preserve
   $\sum_{i=1}^m z_i G_{ij} \ge k$ for arbitrary $k$. Across Algorithms 1–2 (`gridCovSet`, `gridCovIndicator`,
   `gridCovObjective`, `coveredTargetsCount`, `newlyCoveredTargetsCount`), objectives filter strictly over active
   sensors (`active i = true`), and `ragcSweep_inactive_eq` / `ratcSweep_inactive_eq` confirm inactive sensors are
   never modified (`inactive_sensor_filtered_witness`).

---

### Informational Note (Open vs. Closed Ball Boundary in Section 3.4)

In Section 2 (`main.tex`, line 161), $\mathbb{B}_n$ is defined as the *open* unit ball in
$\mathbb{R}^n$, and Eq. (3.13) (line 443) defines
$\mathcal{U}_i^\alpha = s_i^o + \alpha \mathbb{B}_2$. For $u \neq 0$ and $\alpha \ge 0$, the
worst-case point $s_i^w = s_i^o + \alpha \frac{u}{\|u\|}$ in Eq. (3.15) has distance $\alpha$ from
$s_i^o$, so it lies on the boundary of $\mathcal{U}_i^\alpha$ (inside the closed ball
$s_i^o + \alpha \overline{\mathbb{B}}_2$) rather than in the open ball
(`Papers.arxiv_2607_11449.worstCaseLocation_notMem_uncertaintySet2D`,
`Papers.arxiv_2607_11449.worstCaseLocation_mem_closedUncertaintySet2D`).

## Source & Attribution

- **Title**: *Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
- **Author(s)**: Vanshika Datta, C. Nahak
- **Copyright**: Copyright © 2026 Vanshika Datta, C. Nahak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11449v3 (`arXiv:2607.11449v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Boundaries

This formalization covers all mathematical definitions, geometric formulas, feasibility
characterizations, algorithm invariants, and discrepancy repairs in **Sections 2, 3, and 4**
(`Sections 2.1–2.2`, `3.1–3.4`, and `4.1–4.5`, including Algorithms 1–3) of `main.tex`:

- **Section 5 (Simulation results and performance analysis)**: Reports empirical Python simulation
  plots and tables on randomized obstacle and target deployments whose random instances are not
  specified in the source text; these empirical benchmarks are outside the formal scope.
- **Section 3.4 complexity remark**: The passing literature citation to MILP NP-hardness
  (Section 3.4, citing Zishan et al., 2018) is not formalized as a complexity-theoretic reduction.
- **Section 3.2 two-axis angular notation (Eq. (3.3))**: Eq. (3.3) writes
  horizontal/vertical superscripts $\cos^{-1}(\mathbf{o}_i \cdot \mathbf{r}_{ij} / \|\mathbf{r}_{ij}\|)^H$
  and $(\cdot)^V$ without specifying projection operators in $\mathbb{R}^3$; the formalization
  provides both the isotropic 3D cone indicator `coneAngleIndicator` and the rectangular-frustum
  PTZ indicator `ptzSurveillanceIndicator`, which projects $\mathbf{r}_{ij}$ via `projPlaneVec`
  and `projConeAngleIndicator` onto the camera's horizontal and vertical planes (`PTZCamera.opticalAxis`,
  `PTZCamera.horizAxis`, `PTZCamera.vertAxis`) for `cam.horizFOV` and `cam.vertFOV`
  (`ptzSurveillanceIndicator_eq_one_iff_frustum`, `ptzSurveillanceIndicator_eq_one_of_minCone`,
  `ptzSurveillanceIndicator_strict_frustum_witness`).
- **Polygonal clipping (Sections 4.1–4.2)**: General obstacle clipping and exclusion zones are
  modeled directly via Borel-measurable clipped subsets `clippedSensingRegion` with upper and lower
  Lebesgue area bounds, paired with the exact 3D cuboid shadow area (`measureReal_cuboidGroundShadow`),
  exact annular sector area (`sensingRegion2D_area`), Heron's triangle area (`triangleArea_eq_heron`),
  and the six horizontal-line sector intersection coordinates `P₁`–`P₆`.

---

## Module Overview

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2607_11449/RobustFeasibilityModel.lean` | Section 2.1 (RRF, Minkowski gauge, Chuong–Jeyakumar formula, uncoupled-set counterexample), Section 2.2 (2D annular sensing region, `atan2` equivalence & branch-cut witness, polar area), and Section 3.4 (uncertainty balls, worst-case/robust positions, grid coverage count) |
| `Papers/arxiv_2607_11449/CameraAndObstacleGeometry.lean` | Section 3.1 (3D PTZ camera optics, hyperfocal range, FOV/resolution monotonicity, orthonormal camera axes), Section 3.2 (surveillance indicators, projected rectangular-frustum PTZ indicator, & angular-interval counterexample), and Section 3.3 (3D cuboid line-of-sight ground shadow decomposition & exact Lebesgue area, clipped sensing regions) |
| `Papers/arxiv_2607_11449/SectorIntersectionsAndArcs.lean` | Sections 4.1–4.2 (`P₁`–`P₆` horizontal intersections, `P₂`/`P₃` sign repair, Cases 1–6 sideline/arc membership, Heron's formula, sideline & circular-arc bridges) |
| `Papers/arxiv_2607_11449/AlgorithmsAndScheduling.lean` | Section 4.3 (`active`-filtered RAGC, Algorithm 1), Section 4.4 (`active`-filtered RATC & target $k$-coverage, Algorithm 2), Section 4.5 (RATS sleep scheduling, Algorithm 3, exact $1$-coverage & private-target irredundancy, generalized `ratsScheduleK`, $k = 2$ counterexample), and concrete Euclidean multi-sensor & inactive-sensor filtering witnesses |
| `Papers/arxiv_2607_11449/NetworkPipeline.lean` | End-to-end integration of `PTZCamera`, `CuboidObstacle`, `rrfOfLinearSystem`, `robustLocation`, `ragcSweep`, `ratcSweep`, `ratsSchedule`, and `ratsScheduleK`, plus a joint coupled deployment witness running RAGC/RATC/RATS directly on `ptzClippedFootprint` |

---

## Reusable Mathematical Foundations

The paper formalization builds directly on canonical types and theorems from `Mathlib`, `TauCeti`,
and reusable modules in `PaperLib/`:

- **`PaperLib.Optimization.LinearProgramming.RobustFeasibility`**:
  `LinearProgramming.robustCounterpartFeasible`, `LinearProgramming.radiusRobustFeas`,
  `LinearProgramming.hypographSet`, `LinearProgramming.radiusRobustFeas_eq_sInf_gauge` (proved
  Chuong–Jeyakumar formula under standard Lean axioms via `geometric_hahn_banach_compact_closed`),
  `LinearProgramming.eucProdClosedBall`, and `LinearProgramming.radiusRobustFeas_euclidean_eq_sInf`.
- **`PaperLib.Geometry.Euclidean.AnnularSector`**:
  `Real.arctan2`, `EuclideanGeometry.unitDir`, `EuclideanGeometry.annularSector`,
  `EuclideanGeometry.atan2AnnularSector`, `EuclideanGeometry.annularSector_eq_atan2AnnularSector`,
  `EuclideanGeometry.annularSectorSidelines`, `EuclideanGeometry.outerArcInterLeft`,
  `EuclideanGeometry.outerArcInterRight`, `EuclideanGeometry.sidelineHorizInter`, and exact
  Lebesgue area `EuclideanGeometry.measureReal_annularSector`.
- **`PaperLib.Geometry.Convex.MinkowskiNorm` & `PaperLib.Geometry.Polygon.Quadrilateral`**:
  `Convex.IsCenteredSymmetricConvexBody`, `Convex.MinkowskiNormedSpace`, and
  `Affine.Triangle.volume_sq_eq_heron`.
- **`Mathlib` & `TauCeti`**: `gauge`, `TauCeti.Analysis.Convex.Gauge`,
  `Complex.lintegral_comp_polarCoord_symm`, `InnerProductSpace.toDual`, and `EuclideanSpace ℝ (Fin d)`.

---

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Content | Lean Declarations (`namespace Papers.arxiv_2607_11449`) | Module |
|:--- |:--- |:--- |:--- |
| Sec. 2.1, Eqs. (2.1)–(2.2) & Definition 2.1 (Eq. (2.3), L163–184) | Parametric linear system $\sigma^\alpha$, robust counterpart $F_R^\alpha$, and radius of robust feasibility (RRF) $\rho$ | `robustFeasibleSet`, `rrfOfLinearSystem` | `RobustFeasibilityModel` |
| Sec. 2.1, Definition 2.2 (Eq. (2.4)) & Lemma 2.1 (L185–197) | Minkowski gauge function $\phi_\omega$, sublinearity/continuity, closure unit ball, and Minkowski norm characterization | `minkowskiGauge_char_of_convex_zero_mem_interior` | `RobustFeasibilityModel` |
| Sec. 2.1, Eq. (2.5) & Theorem 2.2 (Eq. (2.6), L198–209) | Hypographical set $H(\bar{a},\bar{b})$, Chuong–Jeyakumar exact RRF formula, and uncoupled-set counterexample | `rrf_exact_formula`, `rrf_exact_formula_eucBall`, `erratum_rrf_uncoupled_Z_ne` | `RobustFeasibilityModel` |
| Sec. 2.2, Eq. (2.7) (L211–236) | 2D annular sector sensing region, `atan2` bridge, polar area, branch-cut & zero-radius sharpness witnesses | `sensingRegion2D`, `sensingRegion2D_eq_atan2`, `sensingRegion2D_area`, `erratum_sensingArea_atan2_branchCut`, `self_mem_sensingRegion2D_zero_notMem_atan2` | `RobustFeasibilityModel` |
| Sec. 3.1, Eq. (3.1) (L256–300) | 3D PTZ camera FOV, hyperfocal distance, resolution trade-off, orientation adjustments, orthonormal axes | `PTZCamera`, `PTZCamera.IsPhysical`, `PTZCamera.horizFOV`, `PTZCamera.vertFOV`, `PTZCamera.minRange`, `PTZCamera.maxRange`, `PTZCamera.imagingResolution`, `PTZCamera.adjustOrientation`, `PTZCamera.opticalAxis`, `PTZCamera.horizAxis`, `PTZCamera.vertAxis` | `CameraAndObstacleGeometry` |
| Sec. 3.2, Eqs. (3.2)–(3.6) (L302–347) | Distance, angular cone, rectangular-frustum PTZ two-aperture, and inclination surveillance indicators; relative-angle & frustum separation witnesses | `relTargetVec`, `rangeIndicator`, `coneAngleIndicator`, `projPlaneVec`, `projConeAngleIndicator`, `inclinationIndicator`, `surveillanceIndicator`, `surveillanceIndicator_eq_one_iff`, `ptzSurveillanceIndicator`, `ptzSurveillanceIndicator_eq_one_iff_frustum`, `ptzSurveillanceIndicator_eq_one_of_minCone`, `ptzSurveillanceIndicator_strict_frustum_witness`, `erratum_eqn1_onAxis_false` | `CameraAndObstacleGeometry` |
| Sec. 3.3, Eqs. (3.7)–(3.12) (L348–412) | 3D cuboid occlusion shadow decomposition into trapezoids $O_1, O_2$, exact shadow area, clipped footprints | `CuboidObstacle`, `cuboidBox3D`, `cuboidGroundShadow`, `trapezoidO1`, `trapezoidO2`, `cuboidGroundShadow_ae_eq_union`, `measureReal_trapezoidO1`, `measureReal_trapezoidO2`, `measureReal_cuboidGroundShadow`, `clippedSensingRegion` | `CameraAndObstacleGeometry` |
| Sec. 3.4, Eqs. (3.13)–(3.17) (L438–470) | Uncertainty balls, worst-case/robust positions, grid coverage count, joint 2D deployment witness | `uncertaintySet2D`, `closedUncertaintySet2D`, `worstCaseLocation`, `robustLocation`, `sensorGridCovIndicator`, `gridCovCount`, `intendedDomain_robustSensing_witness` | `RobustFeasibilityModel` |
| Sec. 4.1, Cases 1–6 (Secs. 4.1.1–4.1.6, L497–604) | Horizontal-line sector intersections `P₁`–`P₆`, repaired `P₂`/`P₃`, and Case 1–6 membership theorems | `paperInterP1`–`paperInterP6`, `repairedInterP2`, `repairedInterP3`, `paperInterP1_P4_mem_annularSector`, `repairedInterP2_mem_sidelines_of_case2`, `repairedInterP3_mem_sidelines_of_case3`, `paperInterP5_mem_sidelines_of_case5`, `paperInterP6_mem_sidelines_of_case6`, `erratum_P2_P3_sign_counterexample`, `erratum_P2_P3_notMem_annularSector` | `SectorIntersectionsAndArcs` |
| Sec. 4.2, Eqs. (4.1)–(4.4) (L605–694) | Heron triangle area, sideline equation, circular arc coordinate bounds & outside-quadrant witness | `triangleArea_eq_heron`, `triangleArea_eq_heron_sides`, `mem_sideline_coord_iff_rays`, `mem_innerArc_iff_coords_of_first_quadrant`, `mem_outerArc_iff_coords_of_first_quadrant`, `erratum_arc_coord_interval_counterexample` | `SectorIntersectionsAndArcs` |
| Sec. 4.3, Eq. (4.5) & Algorithm 1 (RAGC, L695–740) | Active-filtered RAGC grid coverage maximization, inactive preservation, and monotone sweep guarantee | `gridCovSet`, `gridCovIndicator`, `gridCovObjective`, `ragcBestAngle`, `ragcSensorStep`, `ragcSweep`, `gridCovObjective_le_ragcSweep`, `ragcSweep_inactive_eq`, `inactive_sensor_filtered_witness` | `AlgorithmsAndScheduling` |
| Sec. 4.4, Eqs. (4.6)–(4.8) & Algorithm 2 (RATC, L742–787) | Active-filtered RATC target $k$-coverage multiplicity, inactive preservation, and monotone sweep guarantee | `targetCovMatrix`, `targetCovLevel`, `IsKTargetCovered`, `coveredTargetsCount`, `newlyCoveredTargetsCount`, `ratcBestAngle`, `ratcSweep`, `isActiveKTargetCovered_one_iff_coveredTargetsCount_eq`, `coveredTargetsCount_le_ratcSweep`, `ratcSweep_inactive_eq`, `ratcSweep_preserves_oneCoverage` | `AlgorithmsAndScheduling` |
| Sec. 4.5, Eqs. (4.9)–(4.10) & Algorithm 3 (RATS, L789–830) | RATS sleep scheduling, $1$-coverage & irredundancy invariants, generalized `ratsScheduleK`, $k = 2$ counterexample | `activeFlag`, `activeSensorCount`, `IsActiveKTargetCovered`, `ratsSchedule`, `ratsSchedule_preserves_oneCoverage`, `ratsSchedule_active_has_private_target`, `ratsScheduleK`, `ratsScheduleK_preserves_kCoverage`, `erratum_rats_kCoverage_counterexample` | `AlgorithmsAndScheduling` |
| Integrated pipeline (Secs. 2–4) | Unified PTZ + cuboid + RRF + RAGC/RATC/RATS pipeline theorems & concrete coupled witness | `ptzClippedFootprint`, `ptzClippedFootprint_cuboid_area`, `robustPTZPipeline_invariants`, `robustPTZPipelineK_invariants`, `samplePTZCuboidPipeline_witness` | `NetworkPipeline` |
