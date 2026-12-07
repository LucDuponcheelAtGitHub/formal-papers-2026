# A Heisenberg Subdivision Scheme with Central Smoothness Loss (`arXiv:2607.05446v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hassan Ugail and Alfonso Carriazo, *A Heisenberg Subdivision Scheme with Central Smoothness Loss* (`arXiv:2607.05446v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Heisenberg Subdivision Scheme with Central Smoothness Loss*
- **Author(s)**: Hassan Ugail, Alfonso Carriazo
- **Copyright**: Copyright © 2026 Hassan Ugail, Alfonso Carriazo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05446 (`arXiv:2607.05446v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in Sections 2–5 of `arXiv:2607.05446v1`, together with exact symbolic verification of the two benchmark control polygons in Section 6 (Examples 1 and 2 at refinement level $k = 1$, where central-coordinate lifting and traversal-order sign reversal already appear) and a constructive intended-domain witness establishing joint consistency of the smallness hypothesis (`SmallnessHyp`), the local non-cancellation condition (`HasLocalNonCancellation`), and the loss of $C^1$ regularity (`¬ ContDiff ℝ 1 Z`). Empirical floating-point plots and numerical tables (Figures 1–4 and Table 1) are outside the scope of the symbolic formalization.

All declarations live inside `namespace Papers.arxiv_2607_05446` and are built directly on canonical upstream mathematical structures:
- `TauCeti.HeisenbergGroup ℝ` and `TauCeti.heisenberg ℝ` (bridged to exponential coordinates `ExpHeis3` via the group isomorphism `expHeis3MulEquiv` and exponential/logarithm maps `expHeisenberg` / `logHeisenberg`),
- `TauCeti.HeisenbergGroup.WithKoranyiMetric` (Korányi gauge metric topology on $\mathrm{Heis}_3$),
- `Real.IsZygmundWith` and `Real.IsZygmund` (Zygmund class $\Lambda_*(\mathbb{R})$).

## Module Map

| Module | Paper Section | Mathematical Content |
| --- | --- | --- |
| [`FourPointScheme.lean`](Papers/arxiv_2607_05446/FourPointScheme.lean) | Section 2 | Four-point subdivision operator $L_4(\omega)$, difference operators $\Delta, \Delta^2$, scaled operators $S(\omega), D_2(\omega)$, intertwining identities ($\Delta L_4 = D_1 \Delta$, $\Delta S = D_2 \Delta$), and piecewise-linear dyadic interpolants |
| [`FourPointConvergence.lean`](Papers/arxiv_2607_05446/FourPointConvergence.lean) | Section 2 | Three-step contraction certificate and geometric contraction of $D_2(1/16)$ at rate $\mu = 934/1000$ (`diff2Op_one_sixteenth_contractive`), $C^1$ convergence of $L_4(1/16)$ (`fourPoint_one_sixteenth_c1_convergence`, Dyn–Gregory–Levin theorem), and general $\omega \in (0, 1/8)$ contraction and $C^1$ convergence (`diff2Op_contractive_of_mem_Ioo`, `fourPoint_c1_convergence_of_mem_Ioo`) |
| [`HeisenbergScheme.lean`](Papers/arxiv_2607_05446/HeisenbergScheme.lean) | Sections 3–4 | Continuous Heisenberg group $\mathrm{Heis}_3$ (`ExpHeis3` $\simeq^*$ `TauCeti.HeisenbergGroup ℝ`), Heisenberg subdivision rule $S_H$, failure of global left-equivariance with exact left-shift formula, difference form of horizontal offsets, explicit odd-point $z$-update ($\omega = 1/16$), block-triangular local Jacobian, and global correction bounds |
| [`CentralConvergence.lean`](Papers/arxiv_2607_05446/CentralConvergence.lean) | Sections 5.1–5.5 | Smallness hypothesis (`SmallnessHyp`), horizontal $C^1$ limit (`horizontal_c1_limit`), exact two-scale central recursion $e^{k+1} = S e^k + \hat{g}^{k+1}$ (`scaled_central_recursion`), uniform convergence of $F_i^k = 2^k R_i^k$ to $f = \frac{1}{4}(XY' - YX')$ and $\sup_i |F_i^k| \to \|f\|_\infty$ for all $\omega \in (0, 1/8)$ (`scaled_correction_tendsto_uniformly`), mean–detail decomposition (`mean_detail_split`), uniform central convergence (`central_uniform_convergence`), and Korányi-metric continuity of $\Gamma = (X, Y, Z)$ (`limit_curve_regularity`) |
| [`CentralZygmundNonC1.lean`](Papers/arxiv_2607_05446/CentralZygmundNonC1.lean) | Section 5.5 | Dyadic Zygmund characterization (`isZygmundWith_of_dyadic_secondDiff`), Zygmund class membership $Z \in \Lambda_*(\mathbb{R})$ with $O(k)$ first-difference upper bound (`central_zygmund_upper_bound`), detail remainder bound (`abs_detail_sub_two_forcing_le`), local non-cancellation (`HasLocalNonCancellation`, `hasLocalNonCancellation_of_localDom`), $\Theta(k)$ linear growth and failure of $C^1$ regularity (`central_limit_not_contDiff_one`), and collinear horizontal degeneracy (`collinear_horizontal_degenerate`) |
| [`NumericalExamples.lean`](Papers/arxiv_2607_05446/NumericalExamples.lean) | Section 6 | Example 1 L-shaped central-coordinate lifting (`lShapedPolygon`, `lShaped_level1_z3`), Example 2 traversal-order sensitivity (`orderPolygonA`, `orderPolygonB`, `order_sensitivity_level1`), and constructive non-vacuity witness (`witnessPolygon_nonC1_witness`) |

## Key Formalized Results

| Paper Reference | Lean Declaration | Summary |
| --- | --- | --- |
| Sec. 2.1, Eq. (2)–(5) (`eq:fourpoint`–`eq:seconddiff`) | `fourPointOp`, `diff1Op`, `scaledDerivOp`, `diff2Op`, `fwdDiff_fourPointOp`, `fwdDiff_scaledDerivOp` | Four-point subdivision mask and exact difference intertwinings |
| Thm. 2.1 (`thm:dgl`) | `diff2Op_one_sixteenth_contractive`, `fourPoint_one_sixteenth_c1_convergence`, `matInfNorm_transMat_prod3`, `thirteen_sixteenths_lt_cube` | Three-step matrix certificate, geometric contraction of $D_2(1/16)$ ($\mu = 934/1000$), and global $C^1(\mathbb{R})$ convergence |
| Sec. 3, Def. 3.1 (`def:scheme`) | `ExpHeis3`, `expHeis3MulEquiv`, `expHeisenberg`, `logHeisenberg`, `expHeisenberg_bch`, `heisSubdivOp` | Group isomorphism with `TauCeti.HeisenbergGroup ℝ`, BCH identity, and Heisenberg subdivision operator $S_H$ |
| Rem. 3.2 (`rem:groupcompat`) | `not_leftEquivariant_heisSubdivOp`, `heisSubdivOp_leftMul_odd`, `heisSubdivOp_central_leftMul` | Non-equivariance of $S_H$ under general left translation, exact left-shift formula, and central equivariance |
| Lem. 4.1 (`lem:offset`) | `horizOffsetX_eq_diff`, `horizOffsetY_eq_diff` | Difference form of the odd-insertion horizontal offsets $a_i^k, b_i^k$ |
| Prop. 4.2 (`prop:formula`) | `sympArea`, `odd_point_z_formula`, `odd_point_z_one_sixteenth`, `heisSubdivOp_x`, `heisSubdivOp_y` | Explicit odd-point coordinate update for general $\omega$ and $\omega = 1/16$ |
| Prop. 4.3, Cor. 4.4 (`prop:jacobian`, `cor:triangular`) | `hasFDerivAt_localInsertMap`, `jacobianBlock_z_col_xy_zero`, `jacobianBlock_xy_subblock`, `localInsertMap_xy_independent_of_z` | Fréchet derivative and block-triangular Jacobian of the local insertion map |
| Prop. 4.5 (`prop:correctionbounds`) | `abs_horizOffsetX_le`, `abs_horizOffsetY_le`, `abs_heisCorrection_le` | Global bounds $|a_i^k|, |b_i^k| \le \frac{5}{8}\|\Delta_h P^k\|_\infty$ and $|R_i^k| \le \frac{5}{8} C_0 \|\Delta_h P^k\|_\infty$ |
| Prop. 5.1 (`prop:horizontal`) | `horizontal_c1_limit`, `iterate_heisSubdivOp_x`, `iterate_heisSubdivOp_y` | $C^1(\mathbb{R})$ convergence of the horizontal channels $(x_i^k, y_i^k)$ |
| Prop. 5.2 (`prop:erecursion`) | `central_diff_recursion_even`, `central_diff_recursion_odd`, `scaled_central_recursion` | Exact two-scale central recursion $e^{k+1} = S e^k + \hat{g}^{k+1}$ |
| Lem. 5.4 (`lem:forcing`) | `forcingLimitFn`, `scaled_correction_tendsto_uniformly` | Uniform convergence $2^k R_i^k \to \frac{1}{4}(XY' - YX')$ and $\sup_i |F_i^k| \to \|f\|_\infty$ for every $\omega \in (0, 1/8)$ |
| Lem. 5.6 (`lem:detail`) | `pairMean`, `pairDetail`, `mean_detail_split`, `scaledCentralDiff_two_mul_eq`, `scaledCentralDiff_two_mul_add_one_eq` | Two-scale mean–detail decomposition $m_i^{k+1} = e_i^k$, $\alpha_i^{k+1} = 2 F_i^k - \frac{1}{8}(e_{i+1}^k - e_{i-1}^k)$ |
| Prop. 5.7, Thm. 5.8 (`prop:zconv`, `thm:cont`) | `central_uniform_convergence`, `limit_curve_regularity` | Uniform convergence of $Z^k$ at rate $(5/8)^k$ and continuity of $\Gamma = (X, Y, Z)$ in the Korányi metric |
| Lem. 5.9 (`lem:dyadiczyg`) | `isZygmundWith_of_dyadic_secondDiff` | Dyadic second-difference characterization of $\Lambda_*(\mathbb{R})$ (see Formalization Notes) |
| Thm. 5.10 (`thm:zygmund`) | `scaled_central_secondDiff_bounded`, `central_zygmund_upper_bound` | Uniform second-difference bound, $Z \in \Lambda_*(\mathbb{R})$, $O(|h|\log(1/|h|))$ modulus, and $O(k)$ first-difference upper bound |
| Cor. 5.11 (`cor:detailbound`) | `abs_detail_sub_two_forcing_le` | Uniform bound $|\alpha_i^{k+1} - 2 F_i^k| \le K_0 / 4$ |
| Def. 5.12 (`def:noncancel`) | `HasLocalNonCancellation`, `hasLocalNonCancellation_of_localDom` | Local non-cancellation condition and sufficient pathwise remainder domination |
| Thm. 5.13 (`thm:nonC1`) | `central_limit_not_contDiff_one` | Linear $\Theta(k)$ growth of scaled central first differences and $Z \notin C^1(\mathbb{R})$ |
| Rem. 5.16 (`rem:generic`) | `collinear_horizontal_degenerate` | Vanishing of $R_i^k$ and reduction to Euclidean subdivision when horizontal control points are collinear |
| Sec. 6.1–6.2 | `lShaped_level1_z3`, `order_sensitivity_level1`, `witnessPolygon_nonC1_witness` | Central lifting ($z_3^1 = 1/4$), traversal-order sensitivity ($1/5$ vs. $-5/16$), and constructive non-vacuity witness |

## Formalization Notes

- **Dyadic Zygmund characterization (Lemma 5.9, `lem:dyadiczyg`, `isZygmundWith_of_dyadic_secondDiff`)**:
  In the preprint, Lemma 5.9 assumes uniform convergence $Z^k \to Z$ on compact intervals together with the dyadic second-difference bound $|z_{i+2}^k - 2 z_{i+1}^k + z_i^k| \le C \cdot 2^{-k}$ for all $k \ge 0$, and states $\sup_x |Z(x + h) - 2 Z(x) + Z(x - h)| \le 8 C |h|$ for all $h \in \mathbb{R}$. Because the hypothesis indexes only dyadic scales $2^{-k} \le 1$ ($k \ge 0$), the $8 C |h|$ estimate applies to scales $0 < |h| < 1$ and does not control large increments $|h| \ge 1$ without an additional global bound (for instance, $Z(x) = x^2$ satisfies the $k \ge 0$ dyadic bound with $C = 2$ while $|Z(x + h) - 2 Z(x) + Z(x - h)| = 2 h^2 > 16 h$ for $h > 8$, and even a bounded function such as $Z(x) = \cos(\pi x / 100)$ violates $8 C |h|$ at $h = 100$). In `isZygmundWith_of_dyadic_secondDiff`, we accordingly:
  1. add the global boundedness hypothesis `hZ_bd : ∀ t : ℝ, |Z t| ≤ B_Z`,
  2. prove the exact `8 * C * h` bound for all `0 < h < 1`, and
  3. combine the small-scale bound with the large-scale estimate `|Real.secondDiff Z x h| ≤ 4 * B_Z ≤ 4 * B_Z * h` (for `h ≥ 1`) to obtain global Zygmund regularity `Real.IsZygmundWith (max (8 * C) (4 * B_Z)) Z` and `Real.IsZygmund Z`.

  This adjustment requires no extra assumption in Theorem 5.10 (`central_zygmund_upper_bound`), since Proposition 5.7 (`central_uniform_convergence`) already establishes global boundedness of the central limit $Z$ under `SmallnessHyp`.
- **Exact rational contraction rate (Theorem 2.1, `thm:dgl`)**:
  Equations (8)–(9) of the preprint report the rounded cube root $(13/16)^{1/3} \approx 0.933$ for the length-3 matrix products of $\{A_0, A_1\}$. In `FourPointConvergence.lean`, we certify the exact rational inequality `13 / 16 < (934 / 1000) ^ 3 < 1` (`thirteen_sixteenths_lt_cube`) and establish `diff2Op_one_sixteenth_contractive` with `dglContractRate = 934 / 1000` (and also prove the sharper three-step $\ell^\infty$ factor `1 / 2` in `abs_iterate_diff2Op_three_le`).
- **Global uniform convergence (Theorem 2.1, Propositions 5.1 and 5.7)**:
  Where the preprint states uniform convergence on compact intervals under a sufficiently small $\varepsilon_0$, the formalization proves global uniform convergence on $\mathbb{R}$ for any bounded initial data (Theorem 2.1) and any `SmallnessHyp P₀ C ε₀` with `0 ≤ C, 0 ≤ ε₀` (Propositions 5.1 and 5.7).
