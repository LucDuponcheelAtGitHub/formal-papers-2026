# Formalization of *"The sad life of lattice triangles"* (`arXiv:2602.23392v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The sad life of lattice triangles*
- **Author(s)**: Christian Aebi, Grant Cairns
- **Copyright**: Copyright © 2026 Christian Aebi, Grant Cairns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23392 (`arXiv:2602.23392v1`, 2026-02-24); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Christian Aebi and Grant Cairns, *"The sad life of lattice triangles"* (`arXiv:2602.23392v1`, `SadTrianglesArX.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no open conjectures or unproved external pillars.

The paper investigates when the classical centers of a planar lattice triangle $T$ — its circumcenter $F$, centroid $G$, and orthocenter $H$ — lie on the integer lattice $\mathbb{Z}^2 \subset \mathbb{R}^2$:

1. **Modulo-$3$ Centroid Criterion & Euler Line Relation**: $G \in \mathbb{Z}^2$ if and only if $v_0 + v_1 + v_2 \equiv (0, 0) \pmod{3}$; moreover $H = 3G - 2F$, so $F \in \mathbb{Z}^2$ implies $H \in \mathbb{Z}^2$.
2. **Complex & Cartesian Circumcenter Formulas**: For a non-degenerate triangle with vertices $O = (0, 0)$, $v_1 = x_1 + i y_1$, and $v_2 = x_2 + i y_2$,
   $$F = \frac{v_1 v_2 (\overline{v_2} - \overline{v_1})}{v_1 \overline{v_2} - \overline{v_1} v_2} = \frac{(x_2^2 + y_2^2)(x_1, y_1) - (x_1^2 + y_1^2)(x_2, y_2)}{2(x_1 y_2 - x_2 y_1)}.$$
3. **Theorem 1 ($\gcd$ Divisibility by $3$)**: If $F \in \mathbb{Z}^2$ and $G \in \mathbb{Z}^2$ for a lattice triangle with vertices $O, (x_1, y_1), (x_2, y_2)$, then $3 \mid \gcd(x_1, y_1, x_2, y_2)$.
4. **Theorem 2 (Parity of Side Sums)**: If $F \in \mathbb{Z}^2$ for a lattice triangle with vertices $O, (x_1, y_1), (x_2, y_2)$, then $x_1 + y_1$ and $x_2 + y_2$ are both even.
5. **Corollary 1 (Integer Area)**: If $F \in \mathbb{Z}^2$ for any lattice triangle $T$, then the area of $T$ is an integer.
6. **Theorem 3 (Lattice Orthocenter & Integer Circumradius)**: If $H \in \mathbb{Z}^2$ and the circumradius $R$ is an integer, then $F \in \mathbb{Z}^2$.
7. **Figures & Counterexamples**: Exact formal verification of Figures 1–4 and all seven numbered examples/counterexamples from the paper.

## Module Organization & Source Correspondence

| Source Item (`SadTrianglesArX.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2602_23392.*`) |
| :--- | :--- | :--- |
| Lattice points, lattice triangles, translations, dilations | `CircumcenterFormula.lean` | `IsLatticePoint`, `IsLatticeTriangle`, `originLatticeTriangle`, `translateTriangle`, `dilateTriangle` |
| Centroid $\pmod 3$ criterion, Euler line $H = 3G - 2F$, rationality, and integer dilation | `CircumcenterFormula.lean` | `centroid_isLatticePoint_iff`, `centroid_isLatticePoint_iff_zmod_three`, `orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter`, `orthocenter_isLatticePoint_of_circumcenter`, `circumcenter_coords_rat_of_isLatticeTriangle`, `exists_pos_nat_dilate_centers_isLatticePoint` |
| Complex & Cartesian circumcenter formulas, Eqs. (1)–(3) | `CircumcenterFormula.lean` | `complexCircumcenter_eq_circumcenter`, `complexCircumcenter_sub_left`, `complexCircumcenter_sub_right`, `two_mul_I_mul_det_mul_circumcenter_eq`, `complexCircumcenter_num_eq`, `two_mul_det_mul_circumcenter_vec`, `two_mul_det_mul_circumcenter_coords`, `circumcenter_eq_cartesian` |
| **Theorem 1**: $F, G \in \mathbb{Z}^2 \implies 3 \mid \gcd(x_1, y_1, x_2, y_2)$ ($\gcd \neq 1$, $3$-dilation, witness) | `MainTheorems.lean` | `dvd_three_coords_of_circumcenter_and_centroid_isLatticePoint`, `dvd_three_gcd_of_circumcenter_and_centroid_isLatticePoint`, `dvd_three_gcd_originLatticeTriangle`, `gcd_ne_one_of_circumcenter_and_centroid_isLatticePoint`, `exists_dilate_three_of_circumcenter_and_centroid_isLatticePoint`, `theorem1_nonvacuous_witness` |
| **Theorem 2**: $F \in \mathbb{Z}^2 \implies 2 \mid (x_1 + y_1) \land 2 \mid (x_2 + y_2)$ (general & witness) | `MainTheorems.lean` | `even_coord_sum_of_circumcenter_isLatticePoint`, `even_coord_sum_originLatticeTriangle`, `even_side_coord_sum_of_circumcenter_isLatticePoint`, `two_dvd_left_of_not_onePlusI_dvd`, `theorem2_proof_step_counterexample`, `theorem2_nonvacuous_witness` (see `## Formalization Notes`) |
| **Corollary 1**: Half-integer lattice area & $F \in \mathbb{Z}^2 \implies \mathrm{Area}(T) \in \mathbb{Z}$ (witness) | `MainTheorems.lean` | `exists_int_two_mul_volume_of_isLatticeTriangle`, `volume_int_of_circumcenter_isLatticePoint`, `corollary1_nonvacuous_witness` |
| **Theorem 3**: $H \in \mathbb{Z}^2 \land R \in \mathbb{Z} \implies F \in \mathbb{Z}^2$ (witness) | `MainTheorems.lean` | `circumcenter_isLatticePoint_of_orthocenter_and_int_circumradius`, `theorem3_nonvacuous_witness` |
| Figure 1 ($O, (2,0), (2,3)$): right triangle, $H \in \mathbb{Z}^2$, $F,G \notin \mathbb{Z}^2$, $3x + 2y = 6$, $R^2 = 13/4$ | `Examples.lean` | `fig1Triangle`, `fig1Triangle_isLattice`, `fig1Triangle_right_angle`, `fig1Triangle_circumcenter`, `fig1Triangle_centroid`, `fig1Triangle_orthocenter`, `fig1Triangle_circumradius_sq`, `fig1Triangle_euler_line` |
| Figure 2 ($O, (12,0), (12,18)$): $6\times$ dilation, $F,G,H \in \mathbb{Z}^2$, $3x + 2y = 36$, area $108$, $R = 3\sqrt{13}$ | `Examples.lean` | `fig2Triangle`, `fig2Triangle_eq_dilateTriangle_fig1Triangle`, `fig2Triangle_isLattice`, `fig2Triangle_circumcenter`, `fig2Triangle_centroid`, `fig2Triangle_orthocenter`, `fig2Triangle_invariants`, `fig2Triangle_euler_line` |
| Example 1 ($O, (2,0), (n,n)$): area $n$, $F = (1, n - 1)$ | `Examples.lean` | `example1Triangle`, `example1Triangle_properties`, `exists_latticeTriangle_volume_eq_pos` |
| Example 2 / Figure 3 ($O, (4,2), (1,5)$): Euler line $y = 7/3$ | `Examples.lean` | `fig3Triangle`, `fig3Triangle_centers`, `fig3Triangle_eulerLine_no_latticePoint`, `fig3Triangle_mem_eulerLine_not_isLatticePoint`, `fig3Triangle_euler_line` |
| Example 3 ($O, (19,17), (11,23)$): $R = 13$, area $125$, $F,G,H \notin \mathbb{Z}^2$ | `Examples.lean` | `example3Triangle`, `example3Triangle_properties` |
| Example 4 / Figure 4 ($O, (6,0), (8,4)$): $F,H \in \mathbb{Z}^2$, $G \notin \mathbb{Z}^2$, $8x + 5y = 44$ | `Examples.lean` | `fig4Triangle`, `fig4Triangle_properties`, `fig4Triangle_euler_line` |
| Example 5 ($O, (2,0), (1,3)$): $G \in \mathbb{Z}^2$, $F \notin \mathbb{Z}^2$ (converse of Thm. 2 is false) | `Examples.lean` | `example5Triangle`, `example5Triangle_properties`, `not_forall_circumcenter_isLatticePoint_of_even_side_coord_sum` |
| Example 6 ($O, (3,3), (3,18)$): $G,H \in \mathbb{Z}^2$, $F \notin \mathbb{Z}^2$ | `Examples.lean` | `example6Triangle`, `example6Triangle_properties` |
| Example 7 ($O, (12,6), (12,18)$): $G,H \in \mathbb{Z}^2$, area $72$, $F \notin \mathbb{Z}^2$ | `Examples.lean` | `example7Triangle`, `example7Triangle_properties` |
| Umbrella re-export | `../arxiv-2602.23392.lean` | Re-exports `CircumcenterFormula`, `MainTheorems`, `Examples` |

## Formalization Notes

All theorem, corollary, formula, and example statements in `arXiv:2602.23392v1` hold as stated. One intermediate step in the proof of Theorem 2 requires a multiplicity correction when formalized in $\mathbb{Z}[i]$:

- **Associate-prime divisibility step in the proof of Theorem 2 (`SadTrianglesArX.tex:261-263`, `arXiv:2602.23392v1`)**: After factoring $2 = (1 + i)(1 - i)$ in $\mathbb{Z}[i]$ in $2i(x_2 y'_1 - x'_1 y_2)F = v'_1 v_2(\overline{v_2} - \overline{v_1})$ (where $v'_1 = x'_1 + i y'_1$ with $x'_1, y'_1 \in \mathbb{Z}$ not both even), the proof deduces from $(1 + i) \mid v'_1$ and $(1 - i) \mid v'_1$ that $2 \mid v'_1$. In $\mathbb{Z}[i]$, however, $1 + i$ and $1 - i = -i(1 + i)$ are associates, so $(1 + i) \mid v'_1$ and $(1 - i) \mid v'_1$ are equivalent and do not by themselves force $2 \mid v'_1$ (disproved on `GaussianInt` at $v'_1 = 1 + i$ in `Papers.arxiv_2602_23392.theorem2_proof_step_counterexample`). Theorem 2 itself holds unconditionally because $2 = -i(1 + i)^2$ has multiplicity $2$ for the prime $1 + i$: cancelling one factor of $1 + i$ from the equation leaves a second factor of $1 + i$ on the left-hand side, forcing $(1 + i)^2 \mid v'_1$ and hence $2 \mid v'_1$ (`Papers.arxiv_2602_23392.two_dvd_left_of_not_onePlusI_dvd`, `Papers.arxiv_2602_23392.even_coord_sum_of_circumcenter_isLatticePoint`).

## Verification

Build, lint, and module-system checks can be run with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2602_23392'
```
