# Zador Theorem for Optimal Quantization with Respect to Bregman Divergences (`arXiv:2604.02354`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Zador Theorem for optimal quantization with respect to Bregman divergences*
- **Author(s)**: Guillaume Boutoille, Gilles Pagès
- **Copyright**: Copyright © 2026 Guillaume Boutoille, Gilles Pagès (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02354 (`arXiv:2604.02354v1`); arXiv math.FA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from `arXiv:2604.02354v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete, machine-checked Lean 4 formalization of `arXiv:2604.02354v1` (`Zador_Article.tex`) inside `namespace Papers.arxiv_2604_02354`, verified solely under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization establishes:
1. **Classical Vector Quantization Infrastructure (`PaperLib.InformationTheory.VectorQuantization.*`)**:
   - General `L^r` quantization distortion and error (`Defs.lean`), positivity and subadditivity of the `d`-dimensional hypercube quantization constant `Q_r([0, 1]^d, N)` (`HypercubeConstant.lean`), exact 1D midpoint optimality `Q_r([0, 1], |·|) = 1 / (2^r (r + 1))` (`HypercubeExact1D.lean`), Mahalanobis dilatation and unit-cube asymptotics with `det(S)^{1/(2d)}` scaling (`Mahalanobis.lean`), Pierce's non-asymptotic `(r + δ)`-moment bound (`Pierce.lean`), dyadic cube-average `L^p` approximation (`CubeApproximation.lean`), singular measure `o(n^{-r/d})` decay (`SingularDecay.lean`), and the classical norm Zador Theorem (`ZadorLower.lean`, `Zador.lean`).
2. **Bregman Divergence Calculus & Optimal Quantizer Existence (`Sections 2.2 & 3`)**:
   - Exact first- and second-order integral Taylor formulas, ray monotonicity, counterexamples to symmetry and the triangle inequality, integrability, Lipschitz/coercive Euclidean comparisons (`property:2chap2(a),(b)`), and full existence, Voronoi boundary nullity, stationary/master equations, strict decrease, and convergence to zero for both `r = 2` (`thm:Existence-bis`) and `r > 2` (`thm:Existence-r-bis`).
3. **Bregman Zador Theorem & Degenerate Convex Corollary (`Sections 4, 5.1, 5.2 & Appendix`)**:
   - Uniform Hessian bounds and the geometric Bregman firewall lemma (`lem:Firewall`) via `ϖ`-contracted subcubes and boundary nets (`Firewall.lean`), the full eight-step proof of `thm:ZadorBregman` (both sharp limit `(a)` under compact support `(i)` or `ε`-interior Hessian boundedness + `(r, δ)`-integrability `(ii)`, and universal `liminf` lower bound `(b)`), and `Corollary 5.1` (`limsup` bound for merely convex `C^2` generators without positive-definite Hessian via Gaussian quadratic perturbation `F + (1 / k) ‖·‖^2`).
4. **Matrix-Field Zador Theorem (`Section 6`)**:
   - Sharp asymptotic quantization rate and universal `liminf` lower bound for continuous symmetric positive-definite matrix fields `S : U → S^{++}(d, ℝ)` under minimal boundary/infinity escape control on `U` (`thm:ZadorFields`), general non-open convex shrinking-domain asymptotics, and the `(√2)^{-1}` factor comparison between `φ_F^{1/2}` and `∇^2 F`.
5. **Examples, Joint Non-Vacuity Witnesses & Formalization Notes Counterexamples**:
   - All seven 1D examples and five higher-dimensional examples (including explicit failures of Fischer's boundary condition for softplus and exponential losses), non-degenerate `d = 2` joint hypothesis witnesses (`Examples.lean`, including a decaying-ellipticity witness `S(x) = (1 + ‖x‖^2)^{-1} I_2`), and six standalone counterexample theorems documenting minor source discrepancies (`ErrataCounterexamples.lean`, detailed in [Formalization Notes](#formalization-notes)).

---

## Source-to-Lean Correspondence Table (`Zador_Article.tex`)

| Source Location (`Zador_Article.tex`) | Mathematical Content | Lean 4 Declarations (`Papers.arxiv_2604_02354`) |
|:--- |:--- |:--- |
| `§2.1, L348–397` | Quantization error `e_r(Γ, P, N)`, `e_{r,n}(P, U, N)`, `Q_r([0,1]^d, N)` | `InformationTheory.quantizationError`, `InformationTheory.optQuantizationError`, `hypercubeConstant_eq_iInf_and_tendsto` (`ZadorBregmanStep5.lean`) |
| `thm:reg_zador(a),(b)` (`L384–418`) | Classical Zador Theorem & universal `liminf` lower bound; Graf–Luschgy Remark 6.3 (`L448–459`) | `tendsto_regularZador_error`, `le_liminf_regularZador_error` (`ZadorBregmanProxy.lean`), `le_liminf_regularZador_error_ennreal`, `integrable_rnDeriv_rpow_of_moment` (`ZadorBregmanStep5.lean`) |
| `thm:reg_zador(c)` (`L408–417`) | Exact 1D `Unif([0,1])` optimal quantizer & `Q_r([0,1]) = 1 / (2^r (r + 1))` | `unitInterval_optQuantizationError_eq_and_unique` (`ZadorBregmanProxy.lean`), `counterexample_unitInterval_k_zero_and_Qr_exponent` (`ErrataCounterexamples.lean`) |
| `§2.1, L474–491` | Open/general convex codebook domain equivalence `e_{r,n}(P, U) = e_{r,n}(P, ℝ^d)` | `realOptQuantizationError_edist_openConvex_eq` (`ZadorBregmanProxy.lean`), `InformationTheory.optQuantizationDistortion_edist_convex_eq` |
| `lem:Pierce` (`L2318–2326`) | Pierce's non-asymptotic `(r + δ)`-moment bound (centered & uncentered) | `exists_pierce_lemma_regular`, `exists_pierce_lemma_edist_centered` (`ZadorBregmanProxy.lean`) |
| `def:Bregdivchap2` (`L495–522`) | Bregman divergence `φ_F(ξ, x)`, strict convexity, Taylor integral formulas, non-symmetry & non-triangle counterexamples | `bregmanDiv`, `bregmanDiv_pos_of_strictConvexOn`, `bregmanDiv_eq_integral_one_sub`, `bregmanDiv_eq_integral_mul`, `exists_bregmanDiv_not_symmetric`, `exists_bregmanDiv_not_triangle` (`BregmanDefs.lean`) |
| `property:2chap2(a),(b)` (`L560–598`) | Lipschitz-gradient upper & coercive-gradient lower Euclidean comparisons + closure extension | `bregmanDiv_le_half_lipschitz_norm_sq`, `exists_continuousOn_closure_extension`, `bregmanOptQuantError_le_sqrt_lipschitz_mul_edist_univ`, `half_coercive_norm_sq_le_bregmanDiv`, `sqrt_half_coercive_mul_edist_le_bregmanOptQuantError` (`BregmanDefs.lean`) |
| `§3, L611–620, 942–949` | Tuple distortion `G_{r,n}`, Bregman–Voronoi cells `C_i(x)` & `ε`-interior `U_ε` | `bregmanTupleDistortion`, `bregmanVoronoiClosed`, `bregmanVoronoiOpen`, `bregmanVoronoiCell`, `epsInterior` (`VoronoiHessian.lean`) |
| `thm:Existence-bis` (`L622–658`) | Existence, barycenter bias-variance identity (`𝔼 X` for `n = 1`), boundary nullity, centroid master equation, strict decrease & decay (`r = 2`) | `setIntegral_bregmanDiv_eq_add_barycenter`, `exists_optimal_bregmanQuantizer_r2`, `injective_and_pos_interior_of_optimal_bregmanQuantizer_r2`, `measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r2`, `bregmanQuantizer_r2_masterEq`, `bregmanQuantizer_r2_eq_cellBarycenter`, `strictAntiOn_realBregmanOptQuantDistortion_r2`, `tendsto_realBregmanOptQuantDistortion_r2_zero` (`OptimalQuantizersR2.lean`) |
| `thm:Existence-r-bis` (`L662–707`) | Existence, Voronoi boundary nullity, cleared & quotient master equations, strict decrease & decay (`r > 2`) | `exists_optimal_bregmanQuantizer_r_gt_two`, `exists_optimal_bregmanQuantizer_r_gt_two_on_subset`, `bregmanQuantizer_r_gt_two_masterEq_cleared`, `bregmanQuantizer_r_gt_two_masterEq`, `bregmanQuantizer_r_gt_two_masterEq_of_nullSingleton`, `measure_iUnion_frontier_bregmanVoronoiCell_eq_zero_r_gt_two`, `strictAntiOn_realBregmanOptQuantDistortion_r_gt_two`, `tendsto_realBregmanOptQuantDistortion_r_gt_two_zero` (`OptimalQuantizersRgt2.lean`, `OptimalQuantizersRgt2Existence.lean`) |
| `§3.1 & §4.1` (`L794–842, 1041–1114`) | 7 one-dimensional & 5 higher-dimensional Bregman divergence examples + `Warning (bis)` | `example1D_quadratic`, `example1D_power`, `example1D_itakuraSaito`, `example1D_kullbackLeibler`, `example1D_logistic`, `example1D_softplus`, `example1D_exponential`, `exampleHD_quadratic`, `exampleHD_mahalanobis`, `exampleHD_additiveMarginal`, `exampleHD_multiplicativeMarginal_repaired`, `exampleHD_softmaxMarginal` (`Examples.lean`) |
| `§4.0, L915–931, 1463–1487` | Bi-Lipschitz Euclidean rate bounds; translation-invariant Bregman divergences are quadratic | `limsup_bregmanOptQuantError_le_of_lipschitz_gradient`, `le_liminf_bregmanOptQuantDistortion_of_coercive_gradient`, `exists_quadratic_of_bregmanDiv_translation_invariant` (`ZadorBregmanStep5.lean`) |
| `thm:ZadorBregman` (`L953–1018`) | Sharp Bregman Zador Theorem `(a)(i),(ii)`, `Measure.support` form, convex shrinking-domain rate & universal `liminf` lower bound `(b)` | `tendsto_realBregmanOptQuantDistortion_zadorBregman`, `tendsto_realBregmanOptQuantError_zadorBregman`, `tendsto_realBregmanOptQuantError_zadorBregman_support`, `tendsto_realBregmanOptQuantError_on_convex_subset`, `le_liminf_bregmanOptQuantError`, `le_liminf_realBregmanOptQuantError` (`ZadorBregman.lean`, `ZadorBregmanCompact.lean`) |
| `prop:ZadorS` & `eq:dilatationS` (`L1129–1162`) | Mahalanobis dilatation on `[A, B]^d` & unit-cube Zador limit with `det(S)^{1/(2d)}` | `mahalanobis_dilatation_eq`, `tendsto_mahalanobis_unitCube` (`ZadorBregmanProxy.lean`) |
| `lem:FirewallLemma` & Appendix (`L1450–1458, 2519–2640`) | Uniform Hessian spectral bounds on compact sets & uniform Bregman firewall on `C_{i, ϖ}` | `exists_uniform_hessian_bounds`, `exists_uniform_bregman_firewall`, `bregmanDiv_segment_le` (`Firewall.lean`) |
| `Corollary 5.1` (`L2408–2444`) | Upper asymptotic rate bound for degenerate convex `C^2` generators (`∇^2 F ≥ 0`) | `limsup_realBregmanOptQuantDistortion_le_of_convex`, `limsup_realBregmanOptQuantError_le_of_convex` (`ZadorBregmanConvex.lean`) |
| `thm:ZadorFields` (`L2446–2516`) | Matrix-field Zador Theorem `(a)(i),(ii)`, universal lower bound `(b)`, convex shrinking-domain rate & `(√2)^{-1}` factor | `tendsto_realMatrixFieldOptQuantDistortion_zadorFields`, `tendsto_realMatrixFieldOptQuantError_zadorFields`, `tendsto_realMatrixFieldOptQuantError_zadorFields_support`, `tendsto_realMatrixFieldOptQuantError_on_convex_subset`, `le_liminf_matrixFieldOptQuantError`, `le_liminf_realMatrixFieldOptQuantError`, `realBregmanZadorConst_rpow_eq_inv_sqrt_two_mul_realMatrixFieldZadorConst_rpow` (`ZadorMatrixField.lean`) |

---

## Formalization Notes

During the formalization of `arXiv:2604.02354v1` (`Zador_Article.tex`), six repairable mathematical discrepancies were identified in auxiliary hypotheses, side remarks, example displays, or geometric constants. None of these affect the main Bregman Zador Theorem (`thm:ZadorBregman`), Corollary 5.1, or the existence theorems (`thm:Existence-bis`, `thm:Existence-r-bis(a),(c)`), and each discrepancy admits a natural, sharp mathematical repair under which the intended statement holds in full generality.

For every item below, `Papers/arxiv_2604_02354/ErrataCounterexamples.lean` provides a standalone, fully machine-checked Lean 4 counterexample theorem (proved from standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`) alongside the sharp amended theorem proved in the main formalization modules.

---

### 1. Boundary/Infinity Escape Control in the Matrix-Field Zador Theorem (`thm:ZadorFields`, `Zador_Article.tex:2466–2502`)

#### Statement in `arXiv:2604.02354v1`
In Section 6 (`Zador_Article.tex:2446–2502`), `S : U → S^{++}(d, ℝ)` is assumed continuous and pointwise symmetric positive-definite on the nonempty open convex set `U ⊂ ℝ^d`, and the asymmetric pseudo-quadratic cost `(ξ, x) ↦ ⟨S(x)(ξ - x) | ξ - x⟩^{1/2}` evaluates `S` at the codeword `x ∈ Γ ⊂ U`. Theorem 6.1 (`thm:ZadorFields`) asserts both:
- **(a)** the sharp Zador limit `n^{1/d} e_{r,n}(P, S) → Q_r([0,1]^d, |·|)^{1/r} ‖det(S)^{r/(2d)} h‖_{d/(d+r)}^{1/r}` under either `(i)` compact support `supp(P) ⊂ U` or `(ii)` `supp_U(P) ⊂ U_η` with `sup_{x ∈ U_η} ‖S(x)‖ < +∞` and `X ∈ L^{r+δ}(P)`, and
- **(b)** the universal `liminf` lower bound for every probability measure `P` on `U`.

In the Bregman setting (`thm:ZadorBregman`), convexity of `F` along the entire ray segment `[ξ, x]` traps any codeword `x` outside a subcube `C_i` at the subcube boundary via Bregman ray monotonicity (`bregmanDiv_segment_le`). For a general matrix field `S(x)` that is NOT the Hessian of a convex potential, `(ξ, x) ↦ ⟨S(x)(ξ - x) | ξ - x⟩` lacks ray monotonicity in `x`: if the smallest eigenvalue `λ_min(S(x))` decays faster than `|x|^{-2}` as `|x| → ∞` (on unbounded `U`) or decays to `0` near `∂U` (even on bounded `U`), a single remote codeword `a_k ∈ U` achieves arbitrarily small distortion simultaneously for all `ξ ∈ supp(P)`.

#### Machine-Checked Counterexamples
- **`Papers.arxiv_2604_02354.nonvacuity_zadorFields_literal_hypotheses`**: confirms that the literal standing and local hypotheses of `thm:ZadorFields(a),(b)` are jointly satisfiable with strictly positive Zador constant (`S = I_1`, `P = Unif([0, 1])`).
- **`Papers.arxiv_2604_02354.counterexample_zadorFields_unbounded_without_ellipticity`**: on `d = 1, U = ℝ`, `S(x) = (1 + x^4)^{-1} I_1`, and `P = Unif([0, 1])` (`r = 2, δ = 1`), all literal hypotheses of `thm:ZadorFields(a)` (both `(i)` and `(ii)` with `‖S(x)‖ ≤ 1` on all of `ℝ`) and `(b)` hold and the Zador constant is strictly positive, yet placing `a_k = k + 2` yields `e_{2, n}(P, S) = 0` for every `n ≥ 1`, giving a counterexample to both `(a)` and `(b)`.
- **`Papers.arxiv_2604_02354.counterexample_zadorFields_bounded_without_ellipticity`**: on the bounded open interval `U = (0, 2) ⊂ ℝ` with `S(x) = x^4 I_1` and `P = Unif([1/2, 3/2])`, all literal hypotheses of `thm:ZadorFields(a)` (both `(i)` and `(ii)` with `‖S(x)‖ ≤ 16` on `U`) and `(b)` hold with strictly positive Zador constant, yet placing `a_k = 1 / (k + 2) ∈ U` yields `e_{2, n}(P, S) = 0` for every `n ≥ 1`.

#### Adjusted Formulation Formalized
The sharp, minimal repair requires only compact-escape control preventing codewords from cheating at `∂U` or `∞`:
`∀ K compact ⊆ U, ∃ K' compact ⊆ U, ∃ c > 0, ∀ ξ ∈ K, ∀ x ∈ U \ K', c ≤ ⟨ξ - x, S(x)(ξ - x)⟩`.
On every compact `K' ⊆ U`, continuity and pointwise positive-definiteness of `S` automatically yield uniform lower ellipticity (`exists_uniform_ellipticity_on_compact` in `ZadorMatrixFieldProxy.lean`), restoring the uniform matrix-field firewall (`exists_uniform_matrixField_firewall`) and proving the full conclusions of `thm:ZadorFields(a),(b)` as well as the convex shrinking-domain remark (`Zador_Article.tex:2508–2512`):
- `Papers.arxiv_2604_02354.tendsto_realMatrixFieldOptQuantError_zadorFields`
- `Papers.arxiv_2604_02354.tendsto_realMatrixFieldOptQuantError_zadorFields_support`
- `Papers.arxiv_2604_02354.tendsto_realMatrixFieldOptQuantError_on_convex_subset`
- `Papers.arxiv_2604_02354.le_liminf_matrixFieldOptQuantError` and `Papers.arxiv_2604_02354.le_liminf_realMatrixFieldOptQuantError`

Global uniform lower ellipticity on `U` implies this escape condition (`matrixFieldEscapeControl_of_elliptic`), whereas `nonvacuity_thm_zadorFields_decaying_ellipticity_d2` (`Examples.lean`, with `S(x) = (1 + ‖x‖^2)^{-1} I_2` on `U = ℝ^2`, where `λ_min(S(x)) → 0` at `∞`) shows the escape condition is strictly weaker.

---

### 2. Radial `δ = 0` Remark After `thm:reg_zador(a)` (`Zador_Article.tex:399`)

#### Statement in `arXiv:2604.02354v1`
Following Theorem 2.1 (`thm:reg_zador(a)`), the remark at `Zador_Article.tex:399` states that for radial distributions `P` one may set `δ = 0` in the moment condition `𝔼 |X|^{r + δ} < +∞`. In fact, heavy-tailed radial distributions with finite `r`-th moment (`δ = 0`) but failing Pierce's `(r + δ)`-moment condition — even purely atomic `O(d)`-symmetric ones — can exhibit slower-than-`n^{-1/d}` quantization decay or positive `liminf` despite having `P^a = 0`.

#### Machine-Checked Counterexample
- **`Papers.arxiv_2604_02354.counterexample_regularZador_radial_delta_zero`**: on `ℝ^1` (`d = 1, r = 1`), the `O(1)`-symmetric dyadic atomic probability measure
  `P = ∑_{m=0}^∞ 2^{-(m+2)} (δ_{a_m} + δ_{-a_m})` with `a_m = 2^m / (m + 1)^2` satisfies `IsProbabilityMeasure P`, `P ∘ U^{-1} = P` for every linear isometry `U` of `ℝ^1`, `∫ |ξ|^1 P(dξ) ≤ 1 < +∞`, and `P ⊥ λ_1` (so Zador's right-hand side is `0`), yet for every `n ≥ 5`, `n · e_{1, n}(P, ℝ) ≥ 1 / 252 > 0`.

#### Adjusted Formulation Formalized
Theorem 2.1 (`thm:reg_zador(a)`) is proved under the standard Pierce moment condition `δ > 0` (`∫ ‖ξ‖^{r + δ} P(dξ) < +∞`) in `Papers.arxiv_2604_02354.tendsto_regularZador_error` (and `InformationTheory.tendsto_realOptQuantizationError_zador`), while `thm:reg_zador(b)` holds unconditionally with no moment assumption (`Papers.arxiv_2604_02354.le_liminf_regularZador_error_ennreal`).

---

### 3. One-Dimensional Unit-Interval Codebook Indexing and `Q_r([0, 1])` Exponent (`Zador_Article.tex:408–417`)

#### Statement in `arXiv:2604.02354v1`
1. In `thm:reg_zador(c)` (`Zador_Article.tex:410`), the unique optimal `n`-quantizer of `Unif([0, 1])` is written `{ (2k - 1) / (2n), k = 0, ..., n }`, which has `n + 1` points and includes `-1 / (2n) ∉ [0, 1]` at `k = 0` (the intended index range is `k = 1, ..., n`, or `{(2k + 1) / (2n) : k = 0, ..., n - 1}`).
2. At `Zador_Article.tex:415`, the distortion constant `Q_r([0, 1])` is written `1 / (2^r (r + 1)^{1/r})` instead of `1 / (2^r (r + 1))` (for `e_{r, n}(Unif([0, 1])) = 1 / (2 n (r + 1)^{1/r})`, raising to the `r`-th power gives `n^r e_{r, n}^r = 1 / (2^r (r + 1))`).

#### Machine-Checked Counterexample & Repair
- **Counterexample**: `Papers.arxiv_2604_02354.counterexample_unitInterval_k_zero_and_Qr_exponent`.
- **Formalized statement**: `Papers.arxiv_2604_02354.unitInterval_optQuantizationError_eq_and_unique` (backed by `InformationTheory.hypercubeConstant_one_abs` and `InformationTheory.eq_stdQuantizer1D_of_integral_eq`).

---

### 4. Quotient Master Equation Denominator for `r > 2` on Atomic Cells (`thm:Existence-r-bis(b)`, `Zador_Article.tex:703`)

#### Statement in `arXiv:2604.02354v1`
Theorem 3.2 (`thm:Existence-r-bis`) allows general Borel probability measures `P` on `U` (including discrete/atomic measures with `|supp(P) ∩ U| ≥ n`). In part `(b)` (`eq:rMastereqbis`, `Zador_Article.tex:703`), the stationary equation for `r > 2` is written in divided form
`x_i = (∫_{C_i(x)} ξ φ_F(ξ, x_i)^{r/2 - 1} P(dξ)) / (∫_{C_i(x)} φ_F(ξ, x_i)^{r/2 - 1} P(dξ))`.
Because `r / 2 - 1 > 0` and `φ_F(x_i, x_i) = 0`, whenever a Voronoi cell `C_i(x)` is concentrated on the atom `{x_i}` itself (`P(C_i(x)) = P({x_i}) > 0` and `P(C_i(x) \ {x_i}) = 0`), both numerator and denominator vanish (`0 / 0`). (Note also the informal sentence at `Zador_Article.tex:796` before the 1D examples: while `thm:Existence-bis` (`r = 2`) indeed drops the infinity condition in dimension `d = 1`, `thm:Existence-r-bis` (`r > 2`) retains its boundary/infinity hypotheses across all `d ≥ 1`.)

#### Machine-Checked Counterexample & Repair
- **Counterexample**: `Papers.arxiv_2604_02354.counterexample_masterEq_r_gt_two_atomic_zero_denom` (`d = 1, r = 3, n = 2, U = ℝ, F(x) = x^2, P = (1/2) δ_0 + (1/2) δ_2, α = (0, 2)` satisfies every hypothesis of `thm:Existence-r-bis`, including `|supp(P) ∩ U| = 2 ≥ n` and `P(interior C_1(α)) = 1/2 > 0`, yet `∫_{C_1(α)} φ_F(ξ, α_1)^{1/2} P(dξ) = 0` and `α_1 ≠ 0`).
- **Amended Theorems**:
  - `Papers.arxiv_2604_02354.bregmanQuantizer_r_gt_two_masterEq_cleared` (unconditional cleared-denominator master equation for all finite measures `P`);
  - `Papers.arxiv_2604_02354.bregmanQuantizer_r_gt_two_masterEq` (quotient form whenever the cell weight integral is nonzero);
  - `Papers.arxiv_2604_02354.bregmanQuantizer_r_gt_two_masterEq_of_diff_singleton_pos` and `Papers.arxiv_2604_02354.bregmanQuantizer_r_gt_two_masterEq_of_nullSingleton` (unconditional quotient form when `P(C_i(x) \ {x_i}) > 0` or `P` is atomless with `P(C_i(x)) > 0`).

---

### 5. Higher-Dimensional Multiplicative `f`-Marginal and Softmax Displays (`Zador_Article.tex:826, 829, 1104–1113`)

#### Statement in `arXiv:2604.02354v1`
1. **Multiplicative `f`-marginal (`Zador_Article.tex:826, 1104–1108`)**: For `F(x_1, x_2) = f(x_1) f(x_2)`, strict convexity of `f` alone does not make `F` convex (for `f(t) = t^2` on `ℝ`, `det ∇^2 F(x_1, x_2) = -12 x_1^2 x_2^2 < 0` on `(ℝ^*)^2`; convexity requires `f > 0, f'' > 0`, and `f f'' > (f')^2`, e.g., `f(t) = t^{-1}` on `(0, ∞)`). In addition, `Zador_Article.tex:826` writes `φ_F(ξ, x) = ∑_{i=1}^d φ_f(ξ_i, x_i) ∏_{j ≠ i} φ_f(ξ_i, x_j)` (for `d = 2`, `φ_f(ξ_1, x_1) φ_f(ξ_1, x_2) + φ_f(ξ_2, x_2) φ_f(ξ_2, x_1)`) and `Zador_Article.tex:1106` writes `φ_F(ξ, x) = φ_f(ξ_1, x_1) f(x_2) + φ_f(ξ_2, x_2) f(x_1)`, omitting the cross-term `(f(ξ_1) - f(x_1))(f(ξ_2) - f(x_2))` in the exact identity
   `φ_F(ξ, x) = φ_f(ξ_1, x_1) f(x_2) + φ_f(ξ_2, x_2) f(x_1) + (f(ξ_1) - f(x_1))(f(ξ_2) - f(x_2))`.
2. **Softmax marginal display (`Zador_Article.tex:829` vs `1111`)**: For `F_λ(x) = λ^{-1} log(∑_{i=1}^d e^{λ f(x_i)})`, `Zador_Article.tex:829` retains an extraneous factor `λ` before the gradient inner-product ratio (`λ` cancels `λ^{-1}` upon differentiating), whereas `Zador_Article.tex:1111` states the exact formula without the extra `λ`.

#### Machine-Checked Counterexample & Repair
- **Counterexample**: `Papers.arxiv_2604_02354.counterexample_multiplicative_marginal_and_softmax_typos`.
- **Amended Theorems**: `Papers.arxiv_2604_02354.exampleHD_multiplicativeMarginal_repaired` and `Papers.arxiv_2604_02354.exampleHD_softmaxMarginal`.

---

### 6. Firewall Subcube Contraction Ratio (`Zador_Article.tex:1451, 2526`)

#### Statement in `arXiv:2604.02354v1`
In Proposition 5.2 (`lem:FirewallLemma`, `Zador_Article.tex:1451`) and Appendix A (`Zador_Article.tex:2526`), the `ϖ`-eroded subcube `C_{i, ϖ} = ∏_{k=1}^d [a_{i,k} + ϖ, a_{i,k} + s - ϖ]` inside a cube `C_i` of edge length `s = L / m` and center `c_i` is described as the image of `C_i` under a contraction centered at `c_i` with ratio `1 - ϖ`. Because `C_i` has side length `s` rather than `2`, scaling `C_i` by `1 - ϖ` around `c_i` produces side length `s (1 - ϖ)` instead of `s - 2 ϖ`; the exact homothety ratio is `1 - 2 ϖ / s = 1 - 2 m ϖ / L` (`0 ≤ ϖ ≤ s / 2`).

#### Machine-Checked Counterexample & Repair
- **Counterexample & Exact Homothety Identity**: `Papers.arxiv_2604_02354.counterexample_firewall_contraction_ratio_one_sub_varpi`.
- **Firewall Theorems Using `contractedBox`**: `Papers.arxiv_2604_02354.exists_uniform_bregman_firewall` (`Firewall.lean`) and `Papers.arxiv_2604_02354.exists_uniform_matrixField_firewall` (`ZadorMatrixFieldProxy.lean`).
