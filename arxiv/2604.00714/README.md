# Characterizations of Fractional Operators via Integral Transforms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Characterizations of fractional operators via integral transforms*
(`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet.

## Source & Attribution

- **Title**: *Characterizations of fractional operators via integral transforms*
- **Author(s)**: Daniel Cao Labora, Marc Jornet
- **Copyright**: Copyright © 2026 Daniel Cao Labora, Marc Jornet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00714 (`arXiv:2604.00714v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Nonempty subsemigroup convention in Lemma 1.1 (`subsemigroup_closure_eq_sub`, `Papers/arxiv_2604_00714/CauchyFunctional.lean`)**: Following Kuczma's convention where subsemigroups are implicitly nonempty, the formalization makes the hypothesis `(hS : (S : Set H).Nonempty)` explicit, since in Mathlib the empty subsemigroup has `AddSubgroup.closure ∅ = {0}` whereas `∅ - ∅ = ∅`.
- **Distributional Fourier compatibility in Theorem 6.1 (`rieszPotential_characterization`, `Papers/arxiv_2604_00714/RieszPotential.lean`)**: Because the convolution $K_\beta \ast f$ of a locally integrable kernel with a Schwartz function $f$ need not itself lie in Schwartz space, the formalization makes explicit the distributional angular Fourier compatibility hypothesis (`h_comp_four`) for the iterated convolution $K_\alpha \ast (K_\beta \ast f)$ used in the Fourier-side index-law step. All hypotheses of `rieszPotential_characterization` are verified for the Euclidean Riesz kernel `rieszKernel n` in `rieszKernel_satisfies_characterization_hypotheses`.

## Scope

- **Zero `sorry`s**: Every definition, lemma, proposition, theorem, corollary, example, and remark
  in `formato_plano_sin_color.tex` (`arXiv:2604.00714v2`) is
  formalized and proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2604_00714` and are
  exported via `Papers/arxiv_2604_00714.lean` across 24 modules.
- **Remark 3.3 complex-valued extensions**: All characterizations across Sections 2–7 (Cartwright–McMullen
  in 1D and several variables, half-line and orthant Laplace characterizations, bounded-domain
  corollaries, Riesz potential characterization, and transmuted Cartwright–McMullen
  characterization) are formalized for both real-valued and real-preserving complex-valued operator
  families.
- **Sharpness and necessity counterexamples**: In addition to all Section 2 axiom-necessity
  constructions (`CartwrightMcMullenNecessity`), the formalization includes verified sharpness
  counterexamples motivating key structural hypotheses of the paper:
  - `piecewiseGluing_not_index_law` (`LaplaceCharacterization1D`): shows naive piecewise gluing of
    a bounded-interval semigroup with $I^\alpha$ on $(T, \infty)$ fails the semigroup law,
    motivating Lemma 4.6 and the scalar-factor extension
    $G^\alpha f = c_\alpha I^\alpha f$ in Corollary 4.7.
  - `counterexample_discontinuous_phi_compOp_not_injective` (`Transmutation`) and
    `counterexample_discontinuous_phi_rl_semigroup_fails` (`TransmutationOperators`): show
    continuity of $\phi \in \Xi$ is necessary for Lemma 7.5, Theorem 7.6, Corollary 7.8, and
    Theorem 7.10.
  - `counterexample_non_translation_invariant_measure_bound` (`Transmutation`): shows translation
    invariance of $\mu$ (in particular, Lebesgue measure) is necessary for the Young-type norm
    bound in Theorem 7.6.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2604_00714.lean` | Umbrella module re-exporting all 24 modules |
| `Papers/arxiv_2604_00714/CauchyFunctional.lean` | Section 1.2: Kuczma subsemigroup extensions (Lemmas 1.1–1.2), cone linearity (Corollary 1.3), restricted-domain Cauchy lemma (Lemma 1.4), Aczél–Erdős nonnegative additivity, Hamel-basis $\pi, \pi+1$ additive map |
| `Papers/arxiv_2604_00714/RiemannLiouville1D.lean` | 1D real (`unitalRLOp1D`) and complex (`complexRLOp1D`) Riemann–Liouville operators on $\mathrm{L}^1(a, T)$, semigroup law, norm continuity, order injectivity, shift conjugation, and real-invariance reduction |
| `Papers/arxiv_2604_00714/CartwrightMcMullenNecessity.lean` | Section 2: Necessity of every axiom of Theorems 2.1 and 2.2 (Theorem 2.3), nonnegative order reparametrization (Theorem 2.4), and non-existence of a positive Hamel basis |
| `Papers/arxiv_2604_00714/MultidimBoxKernel.lean` | Multidimensional box convolution, multivariate RL kernel semigroup law, Stone–Weierstrass polynomial density, $I^{\bar{1}}$ injectivity, and orthant Lerch Laplace uniqueness |
| `Papers/arxiv_2604_00714/MultidimRLCont.lean` | Multidimensional Riemann–Liouville operators on $C([a, T], \mathbb{R})$ |
| `Papers/arxiv_2604_00714/MultidimRLLp.lean` | Multidimensional Riemann–Liouville operators on $\mathrm{L}^p((a, T))$ ($1 \le p < \infty$), semigroup law, and operator-norm continuity on $(0, \infty)^n$ |
| `Papers/arxiv_2604_00714/MultidimRLLpSpectral.lean` | Convolution commutation and spectral/factorization properties on bounded boxes |
| `Papers/arxiv_2604_00714/SimplexLaplaceVanishing.lean` | Simplex Laplace vanishing lemma for bounded-domain convolution roots |
| `Papers/arxiv_2604_00714/BoxConvPowerRoot.lean` | Convolution $p$-th root identification on simplices for box-convolution powers |
| `Papers/arxiv_2604_00714/BoundedDomainCore.lean` | Section 3: Multidimensional Cartwright–McMullen theorem (Theorem 3.1) on $\mathrm{L}^p([0,1]^n)$ and $C([0,1]^n)$ and bounded-box bootstrap |
| `Papers/arxiv_2604_00714/BoundedDomainCorollaries.lean` | Theorems 2.1, 2.2 (with conditions `1'–4'` and `4''`), Remark 3.2, Corollary 4.7, Remark 4.9, Corollary 4.10, Corollaries 5.5 and 5.6, general-box single-point continuity strengthenings, and joint non-vacuity witness |
| `Papers/arxiv_2604_00714/CommutatorScalarFactor.lean` | Section 4.2: Coordinate-multiplier commutator $E_\alpha = [N, J^\alpha] - \alpha I^1 \circ J^\alpha$, Lemma 4.6, Corollary 4.7 via $G^\alpha = c_\alpha I^\alpha$ and Theorem 4.2, Remark 4.8 direct Cauchy deduction, and non-vacuity witness |
| `Papers/arxiv_2604_00714/ComplexBoundedDomainCore.lean` | Complexification infrastructure for $\mathrm{L}^p(\mu, \mathbb{C})$ ($1 \le p < \infty$) and $C(X, \mathbb{C})$ real-preserving bounded linear operators |
| `Papers/arxiv_2604_00714/ComplexBoundedDomainExtensions.lean` | Remark 3.3 complex-valued extensions of Theorem 3.1, Remark 3.2, Corollaries 4.7, 4.10, 5.5, and 5.6, plus joint non-vacuity witness |
| `Papers/arxiv_2604_00714/LaplaceCharacterization1D.lean` | Section 4: Half-line Laplace space $\mathcal{L}$, Theorems 4.1 and 4.2, rational-order Remark 4.4, and piecewise-gluing sharpness counterexample (`piecewiseGluing_not_index_law`) |
| `Papers/arxiv_2604_00714/ComplexLaplace1D.lean` | Remark 3.3 complex-valued extensions of Section 4 Theorems 4.1 and 4.2 on $\mathcal{L}((0, \infty), \mathbb{C})$, plus joint non-vacuity witness |
| `Papers/arxiv_2604_00714/LaplaceCharacterizationMultidim.lean` | Section 5: Multidimensional orthant Laplace space $\mathcal{L}$, Theorems 5.1, 5.2, and 5.4, and 2D joint non-vacuity witness |
| `Papers/arxiv_2604_00714/ComplexLaplaceMultidim.lean` | Remark 3.3 complex-valued extensions of Section 5 Theorems 5.1, 5.2, and 5.4 on $\mathcal{L}((0, \infty)^n, \mathbb{C})$, plus 2D joint non-vacuity witness |
| `Papers/arxiv_2604_00714/RieszKernel.lean` | Euclidean Riesz kernel and potential $\mathcal{I}^\alpha$ ($0 < \alpha < n$), distributional angular Fourier transform $\widehat{\mathcal{I}^\alpha f}(x) = \widehat{f}(x)/\|x\|^\alpha$, and semigroup law |
| `Papers/arxiv_2604_00714/RieszPotential.lean` | Section 6: Riesz potential characterization (Theorem 6.1), left-hand boundary limit Remark 6.2, non-convolution obstruction Remark 6.3, and Remark 3.3 complex-valued extension |
| `Papers/arxiv_2604_00714/Transmutation.lean` | Section 7.1 foundations: `IsBoxStrictlyIncreasing`, `IsContinuousBoxStrictlyIncreasing`, pullback box measure, Definitions 7.1–7.2, Lemma 7.3, and sharpness counterexamples for discontinuous $\phi$ and non-translation-invariant $\mu$ |
| `Papers/arxiv_2604_00714/TransmutationOperators.lean` | Section 7.1–7.2 operators: Lemma 7.5, Theorem 7.6, Definition 7.7, Corollary 7.8, discontinuous-$\phi$ semigroup sharpness counterexample, and non-$C^1$ 2D witness |
| `Papers/arxiv_2604_00714/TransmutationVolterraExample.lean` | Section 7.2, Example 7.9: Mittag-Leffler solution $x(t) = x_a \mathcal{E}_\alpha(\lambda (\phi(t) - \phi(a))^\alpha)$ of the transmuted Volterra integral equation (pointwise and $\mathrm{L}^1$ operator form) and non-vacuity witness |
| `Papers/arxiv_2604_00714/TransmutationCharacterization.lean` | Section 7.3: Theorem 7.10, Remark 3.3 complex version, and non-$C^1$ 2D joint non-vacuity witnesses |

## Paper-to-Lean Correspondence

| Paper Item (`formato_plano_sin_color.tex`) | Lean Declaration (`Papers.arxiv_2604_00714.*`) |
|---|---|
| Lemma 1.1 (Kuczma Thm 4.5.1, L123) | `subsemigroup_closure_eq_sub` |
| Lemma 1.2 (L127) | `existsUnique_addMonoidHom_extend` |
| Corollary 1.3 (L134) | `existsUnique_additive_linear_extension_openCone`, `existsUnique_additive_linear_extension_closedCone`, `exists_eq_sum_mul_of_cauchy_openCone`, `exists_eq_sum_mul_of_cauchy_closedCone` |
| Lemma 1.4 (L145) | `exists_eq_mul_of_cauchy_Ioo_nat` |
| Theorem 2.1 (L168) | `theorem_2_1_cartwrightMcMullen_real` |
| Theorem 2.2 (L178) & Condition 4'' (L189) | `theorem_2_2_cartwrightMcMullen_complex`, `theorem_2_2_cartwrightMcMullen_complex_realPreserving` |
| Theorem 2.3 (L227) | `theorem_2_3_necessity_real`, `theorem_2_3_necessity_complex` |
| Theorem 2.4 (L233) & Remark 2.5 (L243) | `theorem_2_4_nonneg_order_reparam`, `theorem_2_4_nonneg_order_reparam_complex`, `no_positive_hamel_basis_Ioi` |
| Theorem 3.1 (L256) | `theorem_3_1_cartwrightMcMullen_several_Lp`, `theorem_3_1_cartwrightMcMullen_several_cont` |
| Remark 3.2 (L278) | `remark_3_2_cartwrightMcMullen_several_Lp_box`, `remark_3_2_cartwrightMcMullen_several_cont_box` |
| Remark 3.3 (Complex-valued functions, L282) | `theorem_3_1_cartwrightMcMullen_several_Lp_complex`, `theorem_3_1_cartwrightMcMullen_several_cont_complex`, `remark_3_2_cartwrightMcMullen_several_Lp_box_complex`, `remark_3_2_cartwrightMcMullen_several_cont_box_complex`, `halfLine_convolution_rl_characterization_complex`, `halfLine_general_rl_characterization_complex`, `corollary_4_7_L1_zero_Ioo_complex`, `corollary_4_10_L1_Ioo_complex`, `orthant_convolution_rl_characterization_v1_complex`, `orthant_convolution_rl_characterization_v2_complex`, `orthant_general_rl_characterization_complex`, `corollary_5_5_L1_zero_box_complex`, `corollary_5_6_L1_box_complex`, `rieszPotential_characterization_complex`, `rieszPotential_characterization_limit_complex`, `theorem_7_10_cartwrightMcMullen_transmutation_complex` |
| Theorem 4.1 (L298) | `halfLine_convolution_rl_characterization`, `convolution_laplace_continuity_iff` |
| Theorem 4.2 (L316) | `halfLine_general_rl_characterization` |
| Remark 4.4 (L338) | `halfLine_convolution_rl_characterization_rat`, `halfLine_general_rl_characterization_rat` |
| Lemma 4.6 (L349) | `lemma_4_6_auxiliar` |
| Corollary 4.7 (L382) & Remark 4.8 (L408) | `corollary_4_7_via_auxiliar_laplace`, `corollary_4_7_via_auxiliar_cauchy`, `corollary_4_7_L1_zero_Ioo` |
| Remark 4.9 (L413) | `remark_4_9_L1_zero_Ioo_rat` |
| Corollary 4.10 (L419) | `corollary_4_10_L1_Ioo` |
| Theorem 5.1 (L445) | `orthant_convolution_rl_characterization_v1`, `orthant_exists_continuousWithinAt_kernel_iff` |
| Theorem 5.2 (L459) | `orthant_convolution_rl_characterization_v2` |
| Theorem 5.4 (L478) | `orthant_general_rl_characterization` |
| Corollary 5.5 (L496) | `corollary_5_5_L1_zero_box` |
| Corollary 5.6 (L511) | `corollary_5_6_L1_box`, `boundedBox_singlePointCont_Lp`, `boundedBox_singlePointCont_cont` |
| Theorem 6.1 (L532) & Remarks 6.2–6.3 (L545–552) | `rieszPotential_characterization`, `rieszKernel_ae_eq_of_rieszPotential_characterization`, `rieszPotential_characterization_limit`, `natCast_notMem_Ioo_one`, `exists_nonconvolution_riesz_semigroup` |
| Definitions 7.1–7.2 (L575, L590) | `transmutedKernelIntegral`, `kernelIntegral`, `compOp` |
| Lemma 7.3 (L596) | `lemma_7_3_pushforward_integral`, `lemma_7_3_injective_change_of_var`, `lemma_7_3_stieltjes_c1` |
| Lemma 7.5 (L613) | `compOpLpClosedEquiv`, `compOpLpOpenEquiv`, `lemma_7_5_opNorm_compOpLpClosedEquiv`, `lemma_7_5_opNorm_compOpLpOpenEquiv` |
| Theorem 7.6 (L625) | `theorem_7_6_transmutation_kernelIntegral` |
| Definition 7.7 (L658) & Corollary 7.8 (L669) | `transmutedRLIntegral`, `transmutedRLOpOpen`, `corollary_7_8_transmutation_rl` |
| Example 7.9 (L678) | `volterraMittagLefflerSol`, `example_7_9_volterra_mittagLeffler`, `example_7_9_nonvacuity_witness` |
| Theorem 7.10 (L697) | `theorem_7_10_cartwrightMcMullen_transmutation`, `theorem_7_10_cartwrightMcMullen_transmutation_complex` |
