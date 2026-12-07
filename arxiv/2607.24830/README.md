# Formalization of `arXiv:2607.24830v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical derivations, operator-theoretic
identities, finite-element discretizations, and explicit-formula criteria in *A Numerical
Realization of Suzuki's Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its
Universality, and an Operator Form of Weil's Positivity Criterion* (`arXiv:2607.24830v3`) by
Taebong Kim, Youngsik Hong, Minsik Kim, Sunyoung Choi, Jaewon Jang, and Minseo Kim.

## Source & Attribution

- **Title**: *A Numerical Realization of Suzuki's Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator Form of Weil's Positivity Criterion*
- **Author(s)**: Taebong Kim, Youngsik Hong, Minsik Kim, Sunyoung Choi, Jaewon Jang, Minseo Kim
- **Copyright**: Copyright © 2026 Taebong Kim, Youngsik Hong, Minsik Kim, Sunyoung Choi, Jaewon Jang, Minseo Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24830 (`arXiv:2607.24830v3`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All declarations in `Papers/arxiv_2607_24830/` reside in `namespace Papers.arxiv_2607_24830`.

- **Conditional hypotheses**: In Section 3.7 (Result R6 / Theorem 3), the source paper explicitly
  separates the conditional easy direction ("assuming RH, the zero residual `Z_a(ξ)` is uniformly
  bounded in `a` and its mean-square plateau is `a`-independent") from the equivalence with the
  Riemann Hypothesis (`RiemannHypothesis` from Mathlib). Accordingly, the on-line boundedness and
  Cesàro plateau theorems (`norm_zeroResidualCutoff_le_of_rh`, `tendsto_cesaroMeanSqCutoff_of_rh`,
  `cesaroMeanSqCutoff_uniform_bound_of_rh`, `norm_zeroResidual_le_of_rh`,
  `tendsto_cesaro_norm_sq_zeroResidual_of_rh`) take `(hRH : RiemannHypothesis)` explicitly, while
  the unconditional `L²` plateau convergence (`summable_zetaZeroMult_div_im_sub_sq`,
  `tendsto_zeroDiagonalPlateau_atTop`), the off-line exponential growth theorems
  (`tendsto_log_sqrt_cesaroMeanSqCutoff_div_of_not_rh`, `tendsto_offLine_cesaro_growth_zeroResidual`,
  `tendsto_log_norm_zeroResidual_div_of_offLine`), and the full two-way criteria
  (`rh_iff_cesaroMeanSqCutoff_uniform_bound`, `rh_iff_zeroResidualCutoff_bddAbove`) are proved
  unconditionally without extra hypotheses.
- **Analytical vs. empirical boundaries**: As emphasized by the authors in Section 4 ("Honest scope
  and limitations") and Section 5.4 ("Problems left open"), several findings in `arXiv:2607.24830v3`
  combine proved analytical identities with floating-point finite-element measurements, correlation
  tables, or heuristic WKB / regression fits (specifically: the pseudodifferential remainder bounds
  needed to upgrade the symbol-level assembly in R1 to an operator-spectrum asymptotic theorem, the
  measured constant `μ₁ ≈ 0.2347`, the empirical descent fit `σ*(a) - 1/2 ≈ 1.98 a^{-1.38}` in R5,
  the drifting per-channel prefactor `C(a)` in R3, and empirical correlation/KS statistics). Every
  analytical definition, algebraic cancellation, integral/Mellin transform, PNT limit, Fourier–Weil
  representation, Rayleigh–Ritz inequality, Paley–Wiener / Jensen zero-density bound, and matrix
  trace-moment theorem in the paper is formalized in full; purely floating-point tables and open
  heuristic fits are not wrapped as axioms or tautological constants.

## Section-to-Module Mapping

| Source section (`arXiv:2607.24830v3`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| §§2.1–2.2 (Weil form, screw kernel, prime-free window `2a < log 2`) | `Papers/arxiv_2607_24830/WeilForm.lean` | `lambdaL`, `archScrewKernel`, `poleScrewKernel`, `primeScrewKernel`, `zetaScrewKernel`, Gauss `digamma` at `1/4` and `3/4`, small-`t` `O(t³)` expansions (`isBigO_lambdaL_small_t`, `isBigO_archScrewKernel_small_t`, `isBigO_zetaScrewKernel_nhds_zero`), `weilBilinearForm` / `weilQuadraticForm` on `TauCeti.IsInH1ZeroInterval (-a) a`, prime-free vanishing `weilBilinearForm_primeScrewKernel_eq_zero`, quartic-bump positivity witness |
| §2.3 & §3.8 Result R7 (`P₁` FEM, Richardson extrapolation, Rayleigh–Ritz discrimination) | `Papers/arxiv_2607_24830/FiniteElement.lean` | Uniform mesh & hat basis (`femHatFun`), `H₀¹(-a, a)` embedding (`femLift`, `isInH1Zero_femLift`), stiffness & tridiagonal mass matrices (`femStiffnessMatrix`, `femMassMatrix`, `posDef_femMassMatrix`), `threePointRichardson` (`O(h⁶)`) and `dyadicThreePointRichardson` (`O(h³)`), nested prolongation (`femProlong`, `femLift_femProlong`), `femLowestEig_two_mul_le`, `trueLowestEig_le_femLowestEig`, negativity certificate, refinement-ratio limits `1` vs `4` |
| §3.1 Steps 2–3 & §3.2 Result R2 / Theorem 2 (Mellin cosine integral, `Γ'(2) = 1 - γ`, Mellin double-pole universality) | `Papers/arxiv_2607_24830/ArchimedeanMellin.lean` | Improper Mellin cosine limit (`tendsto_integral_rpow_mul_cos_Ioc`), derivative at `s = 2` (`hasDerivAt_mellinCosineIntegral_two`, `archSymbol`), shifted Hurwitz zeta `hurwitzZetaReal` and Laurent constant `-ψ(ν)` at `s = 1`, Mellin identity `hasMellin_lambdaL` / `mellin_lambdaL` (`HasMellin`, `mellin`) on `-1 < Re s < 0`, double-pole limit `2` and residue `B(ν) = 2 - 2γ - 2ψ(ν) - 2 log 2` at `s = -1` |
| §§3.1–3.3 & §3.5(a) (Results R1, R2, R2b, R4(a): closed-form archimedean law, protection theorem, Selberg degree slope, picket-fence spacings) | `Papers/arxiv_2607_24830/ArchimedeanSpectrum.lean` | Linear kernel identity `Q_W^a(c \|t\|; v) = -2c ‖v‖_{L²}²`, quadratic rank-1 protection identity `Q_W^a(c₂ t²; v) = -2c₂ ‖∫ x v'(x) dx‖²`, Dirichlet–Maslov quantization `ξ_k`, `γ` and `ψ(ν)` cancellation into `B₀(q) = log q - 2 log 2` (`archSymbol_sub_two_mul_archLinearCoeff`, `mul_sq_deriv_mellinCosineIntegral_sub_two_mul_archLinearCoeff`), Weyl counting inversion, `k = 1` comparison (`digamma_two`), Selberg-class degree log-slope (`SelbergClass.SelbergLFunction` bridge, degrees `1`–`4`), picket-fence unfolded spacing mean `1` and variance `0` |
| §3.4 Result R3 (Prime-channel strength & Prime Number Theorem) | `Papers/arxiv_2607_24830/PrimeChannelPNT.lean` | `primeChannelStrength`, prime-free vanishing for `2a < log 2`, monotonicity, and unconditional PNT limit `S(a) / ((2a)³ / 6) → 1` (`tendsto_primeChannelStrength_div_cube`) |
| §§3.5–3.6 Results R4–R5 (Truncated prime symbols, shift identities, Fourier–Weil representation) | `Papers/arxiv_2607_24830/PrimeSymbolShift.lean`, `Papers/arxiv_2607_24830/FourierWeilPrime.lean` | `truncPrimeSymbol`, `offCriticalPrimeSymbol`, entire `truncDirichletLogDeriv`, `intervalFourier`, `zeroExtend` shift identities, Plancherel / Fourier–Weil prime form `-(1/π) ∫ D_{e^{2a}}(ξ) ‖v̂(ξ)‖² dξ` (`weilQuadraticForm_primeScrewKernel_eq_fourier`), PNT-mean `-2 D_{e^{2a}}(0) ‖v‖_{L²}²` + nonnegative lift decomposition (`weilQuadraticForm_primeScrewKernel_eq_mean_add_lift`), concrete positivity lift witness |
| §3.7 Result R6 / Theorem 3 (Operator form of Weil's positivity criterion, genuine height cutoffs) | `Papers/arxiv_2607_24830/WeilCriterion.lean` | `zeroSumTerm`, `IsNontrivialZetaZero`, symmetric height cutoffs (`zeroResidualCutoff`, `zeroDiagonalPlateau`, `zeroInfinitePlateau`, `cesaroMeanSqCutoff`), unconditional `L²` summability (`summable_zetaZeroMult_div_im_sub_sq`, `tendsto_zeroDiagonalPlateau_atTop`), conditional `T`-uniform Cesàro bound (`tendsto_cesaroMeanSqCutoff_of_rh`, `cesaroMeanSqCutoff_uniform_bound_of_rh`), off-line `2δ` RMS growth (`tendsto_log_sqrt_cesaroMeanSqCutoff_div_of_not_rh`), two-way criteria (`rh_iff_cesaroMeanSqCutoff_uniform_bound`, `rh_iff_zeroResidualCutoff_bddAbove`), explicit-formula bridge (`analyticPNTBackground`, `operatorExplicitResidual_eq_truncDirichletLogDeriv`) |
| §3.7 Result R6 (Finite benchmark and synthetic injected-zero detection) | `Papers/arxiv_2607_24830/WeilInjectedModels.lean` | Finite-set `zeroResidual` on-line bound & Cesàro diagonalization under RH (`norm_zeroResidual_le_of_rh`, `tendsto_cesaro_norm_sq_zeroResidual_of_rh`), general and conjugate-pair off-line RMS growth (`tendsto_offLine_cesaro_growth_zeroResidual`, `tendsto_log_sqrt_cesaroMeanSq_conjPair_of_offLine`), single-dominant exponential growth (`norm_zeroResidual_ge_of_offLine`, `tendsto_log_norm_zeroResidual_div_of_offLine`), concrete injection witness (`exists_conjPair_offLine_injection_witness`) |
| §3.9 Result R8 (Deficiency element reduction, `W(a, θ; z)`, Paley–Wiener / Jensen zero-density constraint) | `Papers/arxiv_2607_24830/CharacteristicFunction.lean` | Continuous IBP reduction (`deficiency_ibp_identity`), discrete shifted matrix `femShiftedMatrix = Q - λM` positive definiteness, unique solvability, and conformal `H₀¹(-a, a)` lifting (`femDeficiencyVec`, `femDeficiencyFun`), `suzukiCharFun` entireness and exponential type `a`, `e^{φ(a, z)}` zero-invariance, model evaluation `W(a, π; z) = -4i sinh(a) cos(az)` (`suzukiCharFun_exp_pi`, `suzukiCharFun_exp_pi_zero_ne_zero`), Jensen `O(aR)` zero-count bound, exact real zero count and density `modelCharFunZeroCount a R / (2R) → a / π` (`modelCharFunZeroCount_eq_card_Icc`, `tendsto_modelCharFunZeroDensity`), `Complex.zetaZeroCount` density `riemannMeanZeroDensity` (`tendsto_riemannMeanZeroDensity_div_log`), `a → ∞` zero-density divergence (`eventually_modelCharFunZeroDensity_div_riemannMeanZeroDensity_gt`, `eventually_modelCharFunZeroDensity_div_log_gt`) |
| §3.10 Result R9 (Trace-moment structure & non-commutativity) | `Papers/arxiv_2607_24830/TraceMoments.lean` | `normalizedPrimeOp`, `traceMoment`, `centeredOp`, channel additivity, `M`-self-adjointness and mediated-coupling symmetry, von Mangoldt triple-closure selection rule & prime-power Euler factorization (`weightedTripleClosure_eq_zero_of_not_isPrimePow`, `weightedTripleClosure_prime_pow`), fourth-order commutator trace inequality (`fourthOrderAlternatingTrace_le_pairedTrace`, `fourthOrderAlternatingTrace_lt_pairedTrace_iff`) |
