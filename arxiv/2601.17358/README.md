# Generalizations of the Squircle–Lemniscate Relation and Keplerian Dynamics

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zbigniew Fiedorowicz** and **Muthu Veerappan Ramalingam**,
*"Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics"*
(`arXiv:2601.17358v5`).

## Formalization Notes

Source: Zbigniew Fiedorowicz and Muthu Veerappan Ramalingam, *"Generalizations of the
Squircle-Lemniscate Relation and Keplerian Dynamics"*, `arXiv:2601.17358v5`
(`generalized_lemnisquircle_v6.tex`).

### 1. Explicit Radial Central Force Law for `n = 5` (Section 6, Remark 11)

- **Source location**: Section 6, Remark 11 (`generalized_lemnisquircle_v6.tex`, line 587).
- **Published statement**: For `n = 5` (the decic Lamé curve $x^{10} + y^{10} = 1$), the remark
  states
  $$F(r) = C r^2 \bigl(\sqrt{5 r^{10} + 2} - 5 r^5\bigr)^3.$$
- **Mathematical discrepancy and repair**: Writing $c = \cos\theta$, $s = \sin\theta$,
  $u = r^{-1}$, and $w^2 = s^2 c^2 \in [0, 1/4]$, the half-angle identity gives
  $$r^{-10} = u^{10} = c^{10} + s^{10} = 1 - 5 w^2 + 5 w^4.$$
  Solving this quadratic for $w^2 \le \frac{1}{4}$ yields
  $$w^2 = \frac{5 r^5 - \sqrt{5 r^{10} + 20}}{10 r^5},$$
  since $\sqrt{5 r^{10} + 20} = 5 r^5 (1 - 2 w^2)$ for $r > 0$ and $1 - 2 w^2 \ge \frac{1}{2} > 0$.
  Substituting this expression into Theorem 9 ($F(r) = -C r^{4n - 3} w^{2n - 2}$ at $n = 5$,
  where $C = 9 m h^2$) gives
  $$F(r) = -C r^{17} w^8 = -C r^{17} \left(\frac{5 r^5 - \sqrt{5 r^{10} + 20}}{10 r^5}\right)^4
         = -\frac{C}{10000} r^{-3} \bigl(\sqrt{5 r^{10} + 20} - 5 r^5\bigr)^4.$$
  Evaluating at $\theta = 0$ (where $r = 1$, $w^2 = 0$, and the true central force vanishes) and
  at $\theta = \pi / 4$ (where $r = 2^{2/5}$, $w^2 = 1/4$, and the true central force is strictly
  negative for any $m > 0$ and $h \ne 0$) shows that no choice of proportionality constant $C'$
  makes $C' r^2 (\sqrt{5 r^{10} + 2} - 5 r^5)^3$ agree with the central force along the curve.
- **Formalization**:
  - Amended formula: `Papers.arxiv_2601_17358.central_force_n5_repaired` in
    [`ExplicitForceLaws.lean`](Papers/arxiv_2601_17358/ExplicitForceLaws.lean) (and constant-absorbed form
    `Papers.arxiv_2601_17358.central_force_n5_repaired_literal`).
  - Counterexamples for every $m > 0$, $h \ne 0$, and $C' \in \mathbb{R}$ (both at the level of
    Binet's formula and on an actual local Keplerian orbit):
    `Papers.arxiv_2601_17358.erratum_n5_force_counterexample` and
    `Papers.arxiv_2601_17358.n5_kepler_orbit_force_counterexample` in
    [`ExplicitForceLaws.lean`](Papers/arxiv_2601_17358/ExplicitForceLaws.lean).

### 2. Proportionality Constant Conventions (`n = 2, 3, 4`, Section 6, Remark 11)

In Section 6, Remark 11 (`generalized_lemnisquircle_v6.tex`, lines 584–586), the formulas for
$n = 2, 3, 4$ absorb the rational prefactors $1/2$, $1/9$, and $1/8$ from $w^2$ into the
constant $C$. The formalization provides **both** conventions in
[`ExplicitForceLaws.lean`](Papers/arxiv_2601_17358/ExplicitForceLaws.lean):
- Unrescaled `C = (2n - 1) m h^2` from Theorem 9: `central_force_n2`, `central_force_n3`,
  `central_force_n4`.
- Constant-absorbed Remark 11 form ($C = \frac{3}{2} m h^2$, $\frac{5}{9} m h^2$,
  $\frac{7}{8} m h^2$): `central_force_n2_literal`, `central_force_n3_literal`,
  `central_force_n4_literal`.

### 3. Polar Chart Domain for Policle Sector 2D Lebesgue Volume (Section 7, Theorem 12)

For arbitrary real $n > 0$ and $0 \le \alpha \le \frac{\pi}{2n}$, `policle_spiral_relation`
establishes $l = 2 a \sqrt{n}$ unconditionally using the polar-area integral
`polarSectorArea`, and `policle_spiral_volume_relation_nat` establishes the 2D Lebesgue measure
version for every positive integer $n$. Using Euclidean rotation invariance of 2D Lebesgue
measure (`volume_polarSectorSet_eq_of_sub_le_two_pi`), [`Policles.lean`](Papers/arxiv_2601_17358/Policles.lean)
proves the 2D Lebesgue measure identity for **all** real $n > 0$ whenever the polar sector does
not wrap past a full turn ($\alpha \le 2\pi$):
- `policle_spiral_volume_relation_of_le_two_pi` (all $n > 0$ with $0 \le \alpha \le \min(\frac{\pi}{2n}, 2\pi)$),
- `policle_spiral_volume_relation_firstQuadrant` (all $n > 0$ in the first quadrant $\alpha \le \frac{\pi}{2}$,
  matching the paper's Section 1 scope remark), and
- `policle_spiral_volume_relation_ge_quarter` (all $n \ge \frac{1}{4}$ unconditionally on
  $0 \le \alpha \le \frac{\pi}{2n}$, alongside `policle_spiral_volume_relation` for $n > \frac{1}{2}$).

When $0 < n < \frac{1}{4}$ and $\alpha > 2\pi$, the polar sector wraps more than one full turn
and overlaps itself in $\mathbb{R}^2$, so `volume (polarSectorSet (policleRadius n) 0 α)` is
strictly smaller than `ENNReal.ofReal (polarSectorArea (policleRadius n) 0 α)`.

## Source & Attribution

- **Title**: *Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics*
- **Author(s)**: Zbigniew Fiedorowicz, Muthu Veerappan Ramalingam
- **Copyright**: Copyright © 2026 Zbigniew Fiedorowicz, Muthu Veerappan Ramalingam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.17358 (`arXiv:2601.17358v5`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, identities, theorems, corollaries, and remarks from Sections 1–7 of
`arXiv:2601.17358v5` are formalized in Lean 4 (`v4.36.0`) inside
`namespace Papers.arxiv_2601_17358` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). A formula discrepancy in Section 6, Remark 11 (`n = 5`) is
documented, shown not to hold as stated via counterexample, and repaired in `## Formalization Notes`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Curves.lean`](Papers/arxiv_2601_17358/Curves.lean) | Planar polar coordinates (`polarPoint`, `polarPoint_toComplex`), sinusoidal spirals `r^n = cos(n θ)`, complex polynomial lemniscate identification `\|z^n - 1/2\| = 1/2` (`mem_sinusoidal_polynomialLemniscate_iff`), generalized Lamé curves `\|x\|^(2n) + \|y\|^(2n) = 1`, superellipse regions, policles `r^4 = n sin^2(n θ) / (1 - \|cos(n θ)\|^(2n))`, arc-length integrals, and polar sector areas |
| [`PolarGeometry.lean`](Papers/arxiv_2601_17358/PolarGeometry.lean) | 2D Lebesgue area formula `volume (polarSectorSet r θ₁ θ₂) = ENNReal.ofReal (polarSectorArea r θ₁ θ₂)` (`volume_polarSectorSet_eq`, `volume_polarSectorSet_eq_of_sub_le_two_pi`), Euclidean polar velocity norm (`norm_deriv_polarPoint_curve`), and `deriv`-based polar arc-length integrals (`sinusoidalSpiralPoint_arcLength_eq`) |
| [`FundamentalIdentity.lean`](Papers/arxiv_2601_17358/FundamentalIdentity.lean) | Theorem 1 (`fundamental_integral_theorem`), Levin's integral identity (`levin_integral_identity`), and Remark 2 Beta/Gamma evaluations of Lamé quadrant area and sinusoidal spiral half-leaf arc length |
| [`SuperellipseArea.lean`](Papers/arxiv_2601_17358/SuperellipseArea.lean) | Remark 3 and Corollary 4 superellipse and Lamé enclosed 2D areas (`superellipse_area_eq`, `lameRegionSet_volume_eq`) and the full sinusoidal spiral perimeter identity `P = 2^(1/n - 1) n A` (`sinusoidalSpiral_perimeter_eq_mul_lame_area`, `sinusoidalSpiralPoint_perimeter_eq_mul_lame_area`) |
| [`GeometricRelations.lean`](Papers/arxiv_2601_17358/GeometricRelations.lean) | Theorem 5 (`siegel_relation`), Corollary 6 (`siegel_corollary`), Remark 7 `n = 2` radial relation `S^4 = 1 + R^2` (`siegel_n2_radial_relation`), Remark 8 deduction of Theorem 1 (`siegel_deduces_fundamental_integral_theorem`), the Keplerian-versus-uniform motion duality (`kepler_uniform_sector_arc_duality`, `kepler_uniform_rate_duality`, `kepler_uniform_global_octant_halfLeaf_duality`), and its non-vacuity witness (`exists_kepler_uniform_rate_duality_witness`) |
| [`CentralForce.lean`](Papers/arxiv_2601_17358/CentralForce.lean) | Binet's central force equation, Theorem 9 (`central_force_formula`), Newtonian–Keplerian realization (`lame_kepler_newtonian_force_law`, `lame_kepler_newtonian_force_law_nat`, `hasDerivAt_angle_of_kepler_areal_rate`), local Keplerian orbit existence (`exists_lame_kepler_orbit`, `lame_kepler_newtonian_force_law_witness`), and Remark 10 on `n = 1` circular orbits (`circular_orbit_any_attractive_force`) |
| [`ExplicitForceLaws.lean`](Papers/arxiv_2601_17358/ExplicitForceLaws.lean) | Remark 11 half-angle expansion (`lame_half_angle_expansion`), polynomial representations of `u^(2n)` in `cos(4 θ)` and `w^2` (`cos_four_mul_eq_one_sub_eight_w_sq`, `lame_inv_rpow_eq_poly_cos_four`, `lame_inv_rpow_eq_poly_w_sq`), explicit radial force laws `F(r)` for `n = 2, 3, 4, 5` (both unrescaled and constant-absorbed `*_literal` forms), and the `n = 5` counterexamples (`erratum_n5_force_counterexample`, `n5_kepler_orbit_force_counterexample`) |
| [`Policles.lean`](Papers/arxiv_2601_17358/Policles.lean) | Theorem 12 (`policle_spiral_relation`, `policle_spiral_volume_relation`, `policle_spiral_volume_relation_of_le_two_pi`, `policle_spiral_volume_relation_firstQuadrant`, `policle_spiral_volume_relation_ge_quarter`, `policle_spiral_volume_relation_nat`) proving `l = 2 a √n` between sinusoidal spirals and policles, `P = (1, 0)` endpoint lemmas (`sinusoidalSpiralPoint_zero`, `policlePoint_zero`), and the corresponding Keplerian–uniform duality (`exists_policle_kepler_uniform_rate_duality_witness`) |

## Paper-to-Lean Correspondence

| Paper Location | Result | Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. 1–2 | Sinusoidal spirals (`n = 1` circle, `n = 2` lemniscate), polynomial lemniscates `\|z^n - 1/2\| = 1/2`, Lamé curves, polar sector area & Euclidean/polar arc length | `sinusoidalSpiralPoint_one_mem_circle`, `sinusoidalSpiralPoint_two_mem_lemniscate`, `polarPoint_toComplex`, `norm_pow_sub_half_eq_half_iff`, `sinusoidalSpiralPoint_mem_polynomialLemniscate`, `mem_sinusoidal_polynomialLemniscate_iff`, `norm_deriv_polarPoint_curve`, `sinusoidalSpiralPoint_arcLength_eq`, `sinusoidalSpiral_arcLength_eq`, `lame_polarSectorArea_eq`, `volume_polarSectorSet_eq`, `volume_polarSectorSet_eq_of_sub_le_two_pi` |
| Sec. 3, Thm. 1 | Fundamental integral identity (`2^(1/n)` factor) & Levin's integral identity | `fundamental_integral_theorem`, `fundamental_integral_theorem_nat`, `levin_integral_identity` |
| Sec. 3, Rem. 2 | Beta/Gamma evaluations of Lamé quadrant area & sinusoidal spiral arc length | `lame_quadrant_beta_gamma_eq`, `sinusoidal_half_leaf_gamma_intermediate`, `sinusoidal_half_leaf_beta_gamma_eq`, `fundamental_integral_theorem_of_beta_gamma` |
| Sec. 3, Rem. 3 & Cor. 4 | Superellipse area `2^(1 - 2/α) ϖ_α a b` & spiral perimeter `P = 2^(1/n - 1) n A` | `superellipse_area_eq`, `lameRegionSet_volume_eq`, `sinusoidalSpiral_principalLeaf_arcLength_deriv_eq`, `sinusoidalSpiralPoint_principalLeaf_arcLength_eq`, `sinusoidalSpiral_perimeter_eq_mul_lame_area`, `sinusoidalSpiralPoint_perimeter_eq_mul_lame_area` |
| Sec. 4, Thm. 5, Cor. 6, Rem. 7 & Rem. 8 | Pointwise & sector-area generalizations of Siegel's squircle–lemniscate relation (`2^(1 + 1/n)` factor) and `n = 2` relation `S^4 = 1 + R^2` | `siegel_relation`, `siegel_corollary`, `siegel_corollary_volume_deriv_eq`, `siegel_n2_radial_relation`, `siegel_deduces_fundamental_integral_theorem` |
| Sec. 5 | Keplerian motion on Lamé curves vs. uniform motion on sinusoidal spirals (`lcm(8, 2n)` cycle, global octant/half-leaf symmetry & witness) | `kepler_uniform_sector_arc_duality`, `kepler_uniform_sector_volume_arc_duality`, `kepler_uniform_rate_duality`, `kepler_uniform_global_octant_halfLeaf_duality`, `exists_kepler_uniform_rate_duality_witness`, `keplerSpiralCyclePeriod_is_order` |
| Sec. 6, Thm. 9 & Rem. 10 | Binet central force law `-C r^(4n - 3) \|sin θ cos θ\|^(2n - 2)` (`C = (2n - 1) m h^2`), areal-rate bridge, orbit witness & `n = 1` remark | `binet_central_force_from_kepler`, `hasDerivAt_angle_of_kepler_areal_rate`, `central_force_formula`, `central_force_formula_nat`, `lame_kepler_newtonian_force_law`, `lame_kepler_newtonian_force_law_nat`, `exists_lame_kepler_orbit`, `lame_kepler_newtonian_force_law_witness`, `circular_orbit_any_attractive_force` |
| Sec. 6, Rem. 11 | Half-angle polynomial reduction in `cos(4 θ)` and `w^2` & explicit radial forces `F(r)` for `n = 2, 3, 4, 5` | `lame_half_angle_expansion`, `cos_four_mul_eq_one_sub_eight_w_sq`, `lame_inv_rpow_eq_poly_cos_four`, `lame_inv_rpow_eq_poly_w_sq`, `central_force_n2`, `central_force_n2_literal`, `central_force_n3`, `central_force_n3_literal`, `central_force_n4`, `central_force_n4_literal`, `central_force_n5_repaired`, `central_force_n5_repaired_literal`, `erratum_n5_force_counterexample`, `n5_kepler_orbit_force_counterexample` |
| Sec. 7, Thm. 12 | Policle–sinusoidal spiral identity `l = 2 a √n`, `P = (1, 0)` endpoints & Keplerian–uniform duality | `policlePoint_radial_projection`, `sinusoidalSpiralPoint_zero`, `policlePoint_zero`, `policle_spiral_relation`, `policle_spiral_volume_relation`, `policle_spiral_volume_relation_of_le_two_pi`, `policle_spiral_volume_relation_firstQuadrant`, `policle_spiral_volume_relation_ge_quarter`, `policle_spiral_volume_relation_nat`, `policle_kepler_uniform_sector_arc_duality`, `policle_kepler_uniform_sector_volume_arc_duality`, `policle_kepler_uniform_sector_volume_arc_duality_of_sub_le_two_pi`, `policle_kepler_uniform_rate_duality`, `exists_policle_kepler_uniform_rate_duality_witness` |
