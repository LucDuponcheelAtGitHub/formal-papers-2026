# An Extension of a Critical Hardy–Rellich Inequality: Explicit Constants and the Sharp Weight Range

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Majdoub, *"An extension of a critical Hardy--Rellich inequality: explicit constants and the sharp weight range"* (`arXiv:2606.15668v1`, 2026-06-14).

## Formalization Notes

The following statement discrepancy was noted in the compiled LaTeX source (`Final12062026.tex`) of Mohamed Majdoub, *An extension of a critical Hardy--Rellich inequality: explicit constants and the sharp weight range* (`arXiv:2606.15668v1`, 2026-06-14). All weighted Emden--Fowler estimates proved directly in Sections 2--4 (`a ∉ {0, N}` for `N ≥ 2` with the explicit constant `(1.5)`), all radial-subspace estimates and optimal constants (`N ≥ 1`, `a ≠ N`), all one-dimensional results (`N = 1`, `a ≠ 1`), and the Muckenhoupt $A_N(\mathbb{R}^N)$ weighted Calderón--Zygmund estimate `(3.7)` hold as stated.

### 1. Unweighted (`a = 0`) Critical Hardy--Rellich Inequality on Non-Radial Test Functions for `N ≥ 2`

- **Source location**: `arXiv:2606.15668v1`, Section 1 (`Final12062026.tex`, Theorem 1.1, lines 126--133; Theorem 1.2, lines 135--142; Corollary 1.3, lines 144--151; Theorem 1.4, line 182; Theorem 1.5, lines 188--193; Corollary 1.6, lines 195--204; and Remark 1.8, lines 221--231) and Section 3.5 (lines 480--482).
- **Note**: In Section 3 (`Final12062026.tex`, lines 471--480), the convexity-decoupled weighted Emden--Fowler proof establishes the Hessian Hardy--Rellich inequality
  $$\int_{\mathbb{R}^N} \left|\nabla\!\left(\frac{u(x)}{|x|}\right)\right|^N |x|^a\,\mathrm{d}x \le C_{N,a} \int_{\mathbb{R}^N} |D^2 u(x)|^N |x|^a\,\mathrm{d}x, \qquad u \in C^\infty_c(\mathbb{R}^N \setminus \{0\}),$$
  for every $N \ge 2$ and $a \notin \{0, N\}$ with the explicit constant $C_{N,a} = 2^{N/2 - 1}\bigl[(N/|a|)^N + (N/|N - a|)^N\bigr]$. To cover the single remaining exponent $a = 0$ (where the angular Hardy constant $(N/|a|)^N$ blows up), lines 182, 228--230, and 480--482 cite the unweighted critical inequality of `[Castro2026, Theorem 1.1]` (`arXiv:2511.16537`).

  In dimension $N \ge 2$, however, the unweighted ($a = 0$) inequality does not hold with any finite constant on all of $C^\infty_c(\mathbb{R}^N \setminus \{0\})$, for either $|D^2 u|$ or $|\Delta u|$. Specifically, let $\eta \in C^\infty_c(\mathbb{R})$ satisfy $\eta \equiv 1$ on $[-1, 1]$ and $\mathrm{supp}(\eta) \subset [-2, 2]$, and consider for $M \ge 1$ the linear-harmonic cutoff family
  $$u_M(x) = x_1\,\eta\!\left(\frac{\log |x|}{M}\right) \in C^\infty_c(\mathbb{R}^N \setminus \{0\}).$$
  On the expanding annulus $e^{-M} < |x| < e^M$, $u_M(x) = x_1$ is linear and harmonic ($D^2 u_M \equiv 0$ and $\Delta u_M \equiv 0$), whereas for $N \ge 2$ the angular gradient of $x_1 / |x|$ is non-trivial:
  $$\left|\nabla\!\left(\frac{u_M(x)}{|x|}\right)\right|^2 = \frac{|x|^2 - x_1^2}{|x|^4} \ge \frac{x_2^2}{|x|^4},$$
  so $\int_{\mathbb{R}^N} |\nabla(u_M(x)/|x|)|^N\,\mathrm{d}x \ge c_N M \to +\infty$ as $M \to \infty$ ($c_N > 0$). Meanwhile, on the transition shells $M \le |\log |x|| \le 2M$, $|D^2 u_M(x)| \le K_N (M |x|)^{-1}$, whence
  $$\int_{\mathbb{R}^N} |\Delta u_M(x)|^N\,\mathrm{d}x \le N^{N/2} \int_{\mathbb{R}^N} |D^2 u_M(x)|^N\,\mathrm{d}x = O(M^{1 - N}) \le C_0(N)$$
  uniformly in $M \ge 1$ (and tending to $0$ as $M \to \infty$). Note that the scale-invariance identity in Remark 1.8 (`u(x) mapsto u(c x)` scales both sides by $c^N$ at $a = 0$) holds as stated, just as both sides are invariant ($c^0 = 1$) at the radial critical exponent $a = N$. On the subspace of radial test functions ($N \ge 1$), where the $l = 1$ angular mode is absent, and on all of $C^\infty_c(\mathbb{R} \setminus \{0\})$ in dimension $N = 1$ (where $|x|^2 - x_1^2 \equiv 0$), the $a = 0$ inequality holds and $a = N$ is indeed the unique excluded exponent.
- **Lean counterexamples**:
  - `Papers.arxiv_2606_15668.not_exists_unweighted_hardy_rellich_hessian` and `not_exists_pos_unweighted_hardy_rellich_hessian` (`Papers/arxiv_2606_15668/CriticalExponent.lean`): refute the $a = 0$ Hessian inequality on $\mathcal{D}(\mathbb{R}^N \setminus \{0\}, \mathbb{R})$ for every $N \ge 2$.
  - `Papers.arxiv_2606_15668.not_exists_unweighted_hardy_rellich_laplacian` and `not_exists_pos_unweighted_hardy_rellich_laplacian` (`Papers/arxiv_2606_15668/CriticalExponent.lean`): refute the $a = 0$ Laplacian inequality on $\mathcal{D}(\mathbb{R}^N \setminus \{0\}, \mathbb{R})$ for every $N \ge 2$.
- **Amended and companion statements**:
  - **Full test space for $N \ge 2$ (`a ∉ {0, N}`)**: `weighted_hardy_rellich_hessian` and `exists_weighted_hardy_rellich_lt_one` (`MainInequalities.lean`), `exists_hardy_rellich_hessian_iff` (`a ≠ 0 ∧ a ≠ N`), `exists_weighted_hardy_rellich_laplacian`, `exists_weighted_hardy_rellich_laplacian_two`, `exists_weighted_hardy_rellich_laplacian_lt_one`, and `exists_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt` (`CriticalExponent.lean`).
  - **Radial subspace for all $N \ge 1$ (`a ≠ N`, including `a = 0`)**: `weighted_hardy_rellich_of_isRadial` and `sSup_radial_hardy_rellich_ratio_eq` (`MainInequalities.lean`), `exists_radial_hardy_rellich_hessian_iff`, `exists_radial_weighted_hardy_rellich_laplacian`, `exists_radial_unweighted_hardy_rellich_laplacian`, and `exists_radial_weighted_hardy_rellich_laplacian_iff_of_mem_muckenhoupt` (`CriticalExponent.lean`).
  - **Dimension $N = 1$ on all test functions (`a ≠ 1`, including `a = 0`)**: `weighted_hardy_rellich_dim_one`, `sSup_weighted_hardy_rellich_dim_one_ratio_eq`, and `exists_weighted_hardy_rellich_dim_one_lt_one` (`MainInequalities.lean`), `exists_hardy_rellich_hessian_dim_one_iff`, `weighted_hardy_rellich_laplacian_dim_one`, and `unweighted_hardy_rellich_laplacian_dim_one` (`CriticalExponent.lean`).

## Source & Attribution

- **Title**: *An extension of a critical Hardy--Rellich inequality: explicit constants and the sharp weight range*
- **Author(s)**: Mohamed Majdoub
- **Copyright**: Copyright © 2026 Mohamed Majdoub (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15668 (`arXiv:2606.15668v1`, 2026-06-14); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_15668/*.lean`, together with this `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2606.15668v1`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All formalized definitions, lemmas, theorems, corollaries, and counterexamples are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **One-dimensional weighted Hardy inequality and Emden–Fowler reformulation (Section 2)**:
  power-weighted Hardy inequality on `𝓓((0, ∞), ℝ)` for `N ≥ 1` and `β ≠ -1` with sharp constant `(N / |β + 1|) ^ N` and Rayleigh-quotient supremum, linear equivalence `𝓓((0, ∞), ℝ) ≃ₗ[ℝ] 𝓓(ℝ, ℝ)` via `r = e^t`, exponentially weighted Emden–Fowler Hardy inequality on `𝓓(ℝ, ℝ)` (`μ ≠ 0`), vanishing of `∫ (v' - v) e^{-t} dt`, and sharpness of `(N / |μ|) ^ N` restricted to radial profiles `w = v' - v` (including the resonant exponent `μ = -N`).
- **Polar gradient decomposition, pointwise Hessian bounds, and radial profiles (Section 3.1–3.2 & Section 4)**:
  punctured Euclidean space `puncturedEuclidean N` and test-function space `𝓓(puncturedEuclidean N, ℝ)`, pointwise Hilbert–Schmidt Hessian norm `hessianHSNorm`, orthogonal polar gradient decomposition, Pythagorean and individual radial/angular Hessian estimates along rays, product-rule identity for `r⁻¹ ∇_{S^{N-1}} u`, exact polar norm-square splitting and two-term convexity decoupling for `∇(u(x) / ‖x‖)`, radial functions `IsRadial`, logarithmic Emden–Fowler parameterization `radialFromLog`, the radial squared Hessian identity `|D²(φ ∘ ‖·‖)|² = (φ'')² + (N - 1)(φ' / r)²`, and weighted Bochner integrability guards.
- **Main weighted Hardy–Rellich Hessian inequalities, dilation scaling, and radial sharpness (Section 1, Section 3.3–3.5 & Section 5.1)**:
  weighted radial (`a ≠ N`) and angular (`a ≠ 0`, via smooth `ε`-regularization along rays) estimates, explicit convexity-split constant `hardyRellichConst N a` for `N ≥ 2` and `a ∉ {0, N}`, sharp one-dimensional inequality (`N = 1`, `a ≠ 1`) with optimal constant `1 / |1 - a|`, origin-centered test-function dilations scaling all weighted integrals by `c ^ (N - a)`, and sharp radial Hardy–Rellich inequality (`N ≥ 1`, `a ≠ N`, including `a = 0`) with optimal constant `(N / |N - a|) ^ N`.
- **Muckenhoupt power-weight thresholds and weighted Calderón–Zygmund estimate (Section 3.6)**:
  Euclidean power weights `euclideanPowerWeight N a x = ‖x‖ₑ ^ a`, sharp necessary and sufficient Muckenhoupt $A_1(\mathbb{R}^N)$ (`-N < a ≤ 0`), $A_p(\mathbb{R}^N)$ (`-N < a < N(p - 1)`), and $A_N(\mathbb{R}^N)$ (`-N < a < N(N - 1)` for `N ≥ 2`) characterizations, and the Coifman–Fefferman weighted Calderón–Zygmund Hessian-by-Laplacian bound via the second-order Riesz transform identity `∂_i ∂_j u = -R_i R_j Δ u`.
- **Critical-exponent obstructions, sharp weight ranges, and Laplacian corollaries (Section 1 & Section 4)**:
  exact Emden–Fowler equivalence at `a = N`, smooth plateau-bump counterexamples refuting `a = N` on radial test functions (`N ≥ 1`) for both `|D²u|` and `|Δ u|`, smooth non-radial dipole-cutoff counterexamples `u_M(x) = x_0 η(log ‖x‖ / M)` refuting `a = 0` on `𝓓(puncturedEuclidean N, ℝ)` for `N ≥ 2`, complete `iff` characterizations of admissible weight exponents (`a ≠ N` on radial functions, `a ≠ 1` in dimension one, and `a ≠ 0 ∧ a ≠ N` on general test functions for `N ≥ 2`), and the resulting weighted and unweighted Laplacian Hardy–Rellich inequalities.

Open questions discussed informally in Section 5 (determination of the optimal non-radial constants in Open Problem 1, nonlocal fractional analogues in Open Problems 2–3, and behavior of the Laplacian inequality outside `-N < a < N(N - 1)`) are open research problems rather than theorems of the paper.

## Section-to-Module Mapping

| Paper Section (`arXiv:2606.15668v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 One-dimensional weighted Hardy inequality (Lemma 2.1, Remark 2.2) & §3.5 Remark 3.3 (1D profile sharpness) | `Papers/arxiv_2606_15668/WeightedHardy.lean` | `posHalfLine`, `testFunctionPosHalfLineEquivTop`, `weighted_hardy_Ioi`, `exists_gt_mul_weighted_hardy_Ioi`, `sSup_weighted_hardy_Ioi_ratio_eq`, `emdenFowler_weighted_hardy`, `integral_deriv_sub_self_mul_exp_neg_eq_zero`, `exists_gt_mul_emdenFowler_deriv_sub_self` |
| §3.1–§3.2 Polar gradient decomposition, Lemma 3.1, Remark 3.2, Eqs. `(3.3)`–`(3.4)` & §4 radial Hessian formula | `Papers/arxiv_2606_15668/PointwiseBounds.lean` | `puncturedEuclidean`, `hessianHSNorm`, `abs_laplacian_pow_le_hessianHSNorm_pow`, `radialDeriv`, `radialSecondDeriv`, `sphericalGrad`, `gradient_eq_radialDeriv_add_sphericalGrad`, `radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le`, `inv_smul_deriv_sphericalGrad_eq`, `norm_gradient_div_norm_sq_eq`, `norm_gradient_div_norm_pow_le`, `IsRadial`, `radialFromLog`, `sq_hessianHSNorm_comp_norm` |
| §1 Theorem 1.2, Theorem 1.4, Remark 1.8, Remark 1.9, §3.3–§3.5 Eqs. `(3.5)`–`(3.6)`, Remark 3.3 & §5.1 radial optimal constant | `Papers/arxiv_2606_15668/MainInequalities.lean` | `hardyRellichConst`, `radialSecondDerivAt`, `radial_part_weighted_bound`, `angular_part_weighted_bound`, `weighted_hardy_rellich_hessian`, `weighted_hardy_rellich_dim_one`, `sSup_weighted_hardy_rellich_dim_one_ratio_eq`, `dilateTestFunction`, `integral_norm_gradient_div_norm_dilateTestFunction`, `weighted_hardy_rellich_of_isRadial`, `sSup_radial_hardy_rellich_ratio_eq`, `exists_nonradial_testFunction_pos_integrals` |
| §3.6 Power weights in $A_N(\mathbb{R}^N)$, Eq. `(3.7)` weighted Calderón–Zygmund inequality & Remark 3.4 | `Papers/arxiv_2606_15668/WeightedCalderonZygmund.lean` | `euclideanPowerWeight`, `isMuckenhouptOne_euclideanPowerWeight_iff`, `isMuckenhouptWeight_euclideanPowerWeight_iff`, `isMuckenhouptWeight_euclideanPowerWeight_dim_iff`, `rieszTransform_rieszTransform_weighted_Lp_bound`, `exists_weighted_calderon_zygmund_hessian`, `exists_weighted_calderon_zygmund_hessian_at_dim` |
| §1 Theorem 1.1, Corollary 1.3, Theorem 1.5, Corollary 1.6, §3.6 Remark 3.4 & §4 critical exponent `a = N` (`Eq. (4.1)`) | `Papers/arxiv_2606_15668/CriticalExponent.lean` | `radial_hardy_rellich_at_dim_iff_emdenFowler`, `not_exists_emdenFowler_critical_bound`, `not_exists_radial_hardy_rellich_at_dim`, `not_exists_hardy_rellich_laplacian_at_dim`, `not_exists_unweighted_hardy_rellich_hessian`, `not_exists_unweighted_hardy_rellich_laplacian`, `exists_radial_hardy_rellich_hessian_iff`, `exists_hardy_rellich_hessian_dim_one_iff`, `exists_hardy_rellich_hessian_iff`, `exists_weighted_hardy_rellich_laplacian`, `exists_radial_weighted_hardy_rellich_laplacian`, `unweighted_hardy_rellich_laplacian_dim_one` |

See `## Formalization Notes` for a formalization note on the unweighted (`a = 0`) non-radial case in dimension `N ≥ 2`.
