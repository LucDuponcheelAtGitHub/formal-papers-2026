# Formalization of `arXiv:2604.28114v1` (`BV quantization of ϕ³-theory on λ-Minkowski space: Tree-level correlation functions`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of every mathematical definition, construction, identity, and tree-level correlation
function calculation in `Algebraic_BV_Lambda_Minkowski_Marija.tex` (`arXiv:2604.28114v1`) under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem`s
and zero external-conjecture axioms. All eight statement discrepancies identified in the source
preprint are formally refuted by explicit counterexamples on genuine carriers and paired with sharp
repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *BV quantization of $ϕ^3$-theory on $λ$-Minkowski space: Tree-level correlation functions*
- **Author(s)**: Djordje Bogdanović, Marija Dimitrijević Ćirić, Stefan Djordjević, Richard J. Szabo
- **Copyright**: Copyright © 2026 Djordje Bogdanović, Marija Dimitrijević Ćirić, Stefan Djordjević, Richard J. Szabo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.28114 (`arXiv:2604.28114v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Errata handling**: Eight statement discrepancies (sign typos, missing symmetrization orderings,
  a false propagator-coincidence assertion, and denominator signs) are formally disproved by
  explicit witnesses in [Formalization Notes](#formalization-notes) alongside their repaired statements and proofs.

## Module Architecture

### Reusable `PaperLib` Modules

| Module | Mathematical Content |
| :--- | :--- |
| `PaperLib.Analysis.SpecialFunctions.TripleBesselIntegral` | Cauchy partial integrals `tripleBesselPartial`, Gaussian-regularized integrals `tripleBesselGaussian`, improper limit `tripleBesselIntegral`, and Hankel-asymptotic convergence `tendsto_tripleBesselPartial_of_nondegenerate` (`O(r^{-1/2})` envelope). |
| `PaperLib.Analysis.SpecialFunctions.TripleBesselEvaluation` | Abelian regularization bridge, 2D Gaussian angular representation, triangle-law closed form `tripleBesselIntegral_of_triangle`, outside-triangle vanishing `tripleBesselIntegral_eq_zero_of_lt`, and concrete equilateral and `(1, 1, 3)` evaluations. |

### Paper Modules (`Papers.arxiv_2604_28114`)

| Module | Paper Coverage & Key Declarations |
| :--- | :--- |
| [`Papers.arxiv_2604_28114`](Papers/arxiv_2604_28114/) | Top-level export of all 15 paper modules for `arXiv:2604.28114v1`. |
| [`Kinematics`](Papers/arxiv_2604_28114/Kinematics.lean) | Minkowski space `Minkowski4`, `minkInner`, `minkSq`, Feynman propagator `feynmanProp`, angular rotation `lambdaRot`, noncommutative star-addition `starAdd`, cylindrical momenta `CylMomentum`, twist/braiding phases, and axial 4-point orientation kinematics. |
| [`Harmonics`](Papers/arxiv_2604_28114/Harmonics.lean) | Differential operators `derivMink`, `derivZ`, `derivPhi`, `boxOp`, plane waves, cylindrical harmonics `cylHarmonic`/`cylHarmonicDual`, Jacobi–Anger expansion, smooth differentiability, and Erratum 1 (`erratum_basisCyl_negFlip_ne`). |
| [`SchwartzFourier`](Papers/arxiv_2604_28114/SchwartzFourier.lean) | Minkowski Fourier transform `minkFourierCLM`/`minkFourierInvCLM`, inverse star-addition `starAddInv`, Haar measure preservation `measurePreserving_starProdEquiv`, and `starFourierCLM` convolution. |
| [`StarProduct`](Papers/arxiv_2604_28114/StarProduct.lean) | Analytic star product `starProd` on `𝓢(Minkowski4, ℂ)`, associativity, cyclicity, braided commutativity `starProd_braided_comm`, and twisted Poincaré momentum coproducts (Eq. (2.5)). |
| [`FormalTwist`](Papers/arxiv_2604_28114/FormalTwist.lean) | Formal bidifferential star series `polyStarCochain` on `MvPolynomial (Fin 4) ℂ`, twist series `twistOpSeries`, `braidedSymm_cylAntifield_phase`, and Erratum 2 (`erratum_cylAntifield_braiding_sign`). |
| [`LInfinityBV`](Papers/arxiv_2604_28114/LInfinityBV.lean) | Cyclic `L_∞`-algebras (`stdMu1`, `stdMu2`, `braidedMu1`, `braidedMu2`), graded symmetric pairing `bvPairing`, Maurer–Cartan action & first-variation equation of motion, and finite-mode classical master equation. |
| [`CylindricalBV`](Papers/arxiv_2604_28114/CylindricalBV.lean) | Gaussian non-vacuity (`nonvacuity_bv_gaussian`), smeared plane-wave vertex/two-point factor (`stdSintSmeared`, `stdG2Smeared`), Hankel duality (`hankelTransform_neg_order_hankelTransform_eq`), and cylindrical `V_R` (`cylVertexCoeff`) and `C₂` (`cylC2Factor`). |
| [`HPTContractions`](Papers/arxiv_2604_28114/HPTContractions.lean) | Standard `S₃`/`S₄` Wick partitions (`stdHPT3_perm_partition`, `stdHPT4_perm_partition`), master braided Wick cancellation (`braidPermPhase_mul_exp_neg_braidPhaseFin`), 4-point channel phase uniqueness (`braidedHPT4ChannelPhase_eq_external`), and 1PI tree word classification. |
| [`StandardThreePoint`](Papers/arxiv_2604_28114/StandardThreePoint.lean) | Repaired standard 3-point correlator `stdG3Smeared`, cyclic/HPT/`λ = 0` theorems, and Erratum 3a (`erratum_stdG3_missing_ordering_ne`). |
| [`StandardThreePointAxial`](Papers/arxiv_2604_28114/StandardThreePointAxial.lean) | Axial 3-point cylindrical decomposition, Jacobi–Anger mode evaluation `stdC3Axial_mode_series_eval`, and Erratum 3b (`erratum_c3Example_sign_and_norm`). |
| [`StandardFourPoint`](Papers/arxiv_2604_28114/StandardFourPoint.lean) | Standard 4-point integrand `stdG4Integrand`, vertex-pair reversal `stdG4OrdSmeared_rev`, repaired `stdG4ChannelSmeared` and `S₄`-invariant `stdG4Smeared`, `λ = 0` reduction, and axial kinematics `stdG4_axial_conservation_and_orientation`. |
| [`StandardCorrelators`](Papers/arxiv_2604_28114/StandardCorrelators.lean) | Compactly supported Schwartz witness for Erratum 4 (`erratum_stdG4_channel_and_prop_ne`), refuting internal propagator coincidence and missing `ψ₁ ↔ ψ₂` channel orderings across `(s, t, u)`. |
| [`BraidedThreePoint`](Papers/arxiv_2604_28114/BraidedThreePoint.lean) | Braided 3-point coefficient `braidedC3Coeff`, HPT contraction `braidedC3Coeff_eq_hpt_contraction`, triangle closed form `braidedC3Coeff_of_triangle`, outside-triangle vanishing, braided symmetries, and Erratum 5 (`erratum_braidedC3_phase_sign`). |
| [`BraidedFourPoint`](Papers/arxiv_2604_28114/BraidedFourPoint.lean) | Braided 4-point channel integrand & amplitude (`braidedC4PropDenom`, `braidedC4ChannelIntegral`, `braidedC4Amplitude`), compact radial support, Heron bounds, and strict `Ioi 0` integrability (`integrableOn_braidedC4ChannelIntegrand_Ioi`). |
| [`BraidedCorrelators`](Papers/arxiv_2604_28114/BraidedCorrelators.lean) | HPT phase uniqueness `braidedC4Amplitude_hpt_phase_unique`, braided `S₄` covariance `braidedC4Amplitude_braided_perm`, Errata 6–7 (`erratum_braidedC4_internal_sign_ne`, `erratum_braidedC4_denom_ne`), and Section 4 structural comparison `braided_vs_std_four_point_structure`. |

## Formalization Notes

The following discrepancies in `Algebraic_BV_Lambda_Minkowski_Marija.tex` (`arXiv:2604.28114v1`) are
refuted by explicit counterexamples proved under standard Lean axioms in `Papers.arxiv_2604_28114`,
alongside the corresponding sharp repairs used throughout the formalization.

1. **Cylindrical antifield basis Bessel-order sign (Section 2.2, Eq. (2.27), `Algebraic_BV_Lambda_Minkowski_Marija.tex:338`)**
   - **Original expression**: writes `c^k(x) = c_{(-E, α, -ℓ, -k_z)}(t, r, φ, z) := J_ℓ(α r) e^{-iℓφ} e^{iEt - ik_z z} ∈ V₂`.
   - **Discrepancy**: evaluating `c_{(-E, α, -ℓ, -k_z)}` via L337 produces `J_{-ℓ}(α r) = (-1)^ℓ J_ℓ(α r)`, which differs by `(-1)^ℓ` from the right-hand side `c_k^*(x) = J_ℓ(α r) e^{-iℓφ} e^{iEt - ik_z z}` whenever `ℓ` is odd.
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_basisCyl_negFlip_ne`](Papers/arxiv_2604_28114/Harmonics.lean) gives `k = (0, 1, 1, 0)` and `x = (0, 1, 0, 0)` with `cylHarmonic k.negFlip x = -J₁(1) ≠ J₁(1) = cylHarmonicDual k x`. Downstream cylindrical pairings (Eq. (2.29)) and Wick contractions use `cylHarmonicDual` (`c_k^*`), linked to `cylHarmonic k.negFlip` by `cylHarmonic_negFlip_eq_neg_one_pow`.

2. **Braided antifield symmetric product phase sign (Section 2.2, Eq. (2.32), `Algebraic_BV_Lambda_Minkowski_Marija.tex:368`)**
   - **Original expression**: writes `c^{k₁} ⊙_R c^{k₂} = e^{+i λ (k_{1z} ℓ₂ - k_{2z} ℓ₁)} c^{k₂} ⊙_R c^{k₁}`.
   - **Discrepancy**: since `∂_z c^k = -i k_z c^k` and `∂_φ c^k = -i ℓ c^k`, the inverse `R`-matrix `R⁻¹ = F² = exp(-i λ (∂_z ⊗ ∂_φ - ∂_φ ⊗ ∂_z))` acting on `c^{k₂} ⊗ c^{k₁}` yields `exp(-i λ (k_{1z} ℓ₂ - k_{2z} ℓ₁))`, with `-i` rather than `+i` (dual to the `+i` phase of the vertex `V_R` in Eq. (2.35)).
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_cylAntifield_braiding_sign`](Papers/arxiv_2604_28114/FormalTwist.lean) refutes the `+i` phase at `λ = π/2`, `k₁ = (0, 0, 0, 1)`, `k₂ = (0, 1, 1, 0)`, `x = (0, 1, 0, 0)`, and `braidedSymm_cylAntifield_phase` proves the `-i` law.

3. **Missing `p₁ ↔ p₂` ordering in the standard plane-wave 3-point correlator (Section 3.1, Eq. (3.3), `Algebraic_BV_Lambda_Minkowski_Marija.tex:428–429`)**
   - **Original expression**: writes a single ordering `G̃_3(p₁, p₂, p₃)_{1PI}^{(0)} = (iℏ)² (-g/3!) (2π)⁴ δ(p₁ +_⋆ p₂ +_⋆ p₃) G̃(p₁) G̃(p₂) G̃(p₃)`.
   - **Discrepancy**: averaging all six HPT Wick contractions gives `(1/2)(δ(p₁ +_⋆ p₂ +_⋆ p₃) + δ(p₂ +_⋆ p₁ +_⋆ p₃))`. Omitting the swapped ordering violates `ψ₁ ↔ ψ₂` symmetry for all `λ ≠ 0`.
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_stdG3_missing_ordering_ne`](Papers/arxiv_2604_28114/StandardThreePoint.lean) constructs an explicit Schwartz witness refuting both `ψ₁ ↔ ψ₂` symmetry of `stdG3PaperSmeared` and equality with the repaired `S₃`-invariant correlator `stdG3Smeared` for every `λ ≠ 0`, `g ≠ 0`, `m`, `ε > 0`, `ℏ ≠ 0`.

4. **Sign, twist-phase sign, and `(2π)` factor in the axial 3-point example (Section 3.1, Eqs. (3.7)–(3.8), `Algebraic_BV_Lambda_Minkowski_Marija.tex:455, 466–467`)**
   - **Original expression**: L455 writes `+g/3!` and `exp(+i λ/2 (p_{1z} ℓ₂ - p_{2z} ℓ₁))`, and L466 carries `+g/3!` and `(2π)³`.
   - **Discrepancy**: the cubic vertex in Eq. (3.3) carries `-g/3!`, the Jacobi–Anger expansion of `e_{(axial p₁) +_⋆ p₂}` gives `-i λ/2 (p_{1z} ℓ₂ - p_{2z} ℓ₁)` (needed to obtain `ϑ₂ - ϑ₃ - π + λ/2 p_{1z}` in Eq. (3.8), L467), and the 2D Hankel mode sum yields `(2π)⁴ = (2π)³ · (2π)` rather than `(2π)³`.
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_c3Example_sign_and_norm`](Papers/arxiv_2604_28114/StandardThreePointAxial.lean) refutes `stdC3PaperExampleCoeff`, `stdC3PaperExampleMode`, and `stdC3PaperDeltaTest`/`stdC3PaperModeTest` against the repaired `stdC3SingleOrdCoeff`, `stdC3AxialMode`, and `stdC3AxialDeltaTest` (`stdC3Axial_mode_series_eval`).

5. **Propagator coincidence claim and omitted channel orderings in the standard 4-point correlator (Section 3.1, Eqs. (3.11), (3.12), (3.13), `Algebraic_BV_Lambda_Minkowski_Marija.tex:490–493, 556–558, 620–622, 687`)**
   - **Original expression**: L687 asserts that the internal propagator momenta coincide across all contributions in each channel, and L490–493 / L556–558 / L620–622 list only two of the four orderings per channel (fixing `(-p₂) +_⋆ (-p₁)` in `s`, and similarly in `t` and `u`).
   - **Discrepancy**: `minkSq ((-p₁) +_⋆ (-p₂)) ≠ minkSq ((-p₂) +_⋆ (-p₁))` and `G̃((-p₁) +_⋆ (-p₂)) ≠ G̃((-p₂) +_⋆ (-p₁))` for `λ ≠ 0`, and omitting the `p₁ ↔ p₂` (resp. `p₁ ↔ p₃`, `p₁ ↔ p₄`) orderings breaks channel and full `S₄` permutation invariance.
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_stdG4_channel_and_prop_ne`](Papers/arxiv_2604_28114/StandardCorrelators.lean) refutes propagator coincidence and gives a single compactly supported Schwartz quadruple refuting `ψ₁ ↔ ψ₂` symmetry of `stdG4PaperChannelSmeared` and `stdG4PaperSmeared` as well as equality with the repaired `stdG4ChannelSmeared` and `S₄`-invariant `stdG4Smeared` (`StandardFourPoint.lean`) for every `λ ≠ 0`, `g ≠ 0`, `m`, `ε > 0`, `ℏ ≠ 0`.

6. **Intermediate phase sign in the braided 3-point correlator (Section 3.2, Eq. (3.18), `Algebraic_BV_Lambda_Minkowski_Marija.tex:742`)**
   - **Original expression**: the second equality of Eq. (3.18) writes `exp(+i λ/2 ∑_{a < b} (p_{az} ℓ_b - p_{bz} ℓ_a))`.
   - **Discrepancy**: the braided Wick contraction in L737–740 and final triangle evaluation in Eq. (3.20) (L796) carry `-i λ/2 ∑_{a < b} (p_{az} ℓ_b - p_{bz} ℓ_a)`.
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_braidedC3_phase_sign`](Papers/arxiv_2604_28114/BraidedThreePoint.lean) separates `braidedC3Coeff` from `braidedC3PaperIntermediate` on a conserved equilateral witness at `λ = π`.

7. **Omitted internal propagator sign and third Bessel index in the braided 4-point correlator (Section 3.2, Eq. (3.23), `Algebraic_BV_Lambda_Minkowski_Marija.tex:820–822`)**
   - **Original expression**: writes `F_{ℓ_a, ℓ_b, ℓ_a + ℓ_b}(α_a, α_b, α_k) F_{ℓ_c, ℓ_d, ℓ_c + ℓ_d}(α_c, α_d, α_k)` without the `(-1)^{ℓ_a + ℓ_b}` propagator factor.
   - **Discrepancy**: each internal cylindrical propagator in Eq. (2.38) (L402) contributes `(-1)^{ℓ_k}` and angular momentum conservation at the two cubic vertices in Eq. (2.33) forces third Bessel indices `-(ℓ_a + ℓ_b)` and `-(ℓ_c + ℓ_d)`; using `+(ℓ_a + ℓ_b)` violates `∑ ℓ_i = 0` when `ℓ_a + ℓ_b ≠ 0` and reverses channel signs by `(-1)^{ℓ_a + ℓ_b}`.
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_braidedC4_internal_sign_ne`](Papers/arxiv_2604_28114/BraidedCorrelators.lean) refutes both `F_{1,0,1}(1,1,1)` vs. `F_{1,0,-1}(1,1,1)` and the 3-channel amplitude `braidedC4WithoutInternalSignAmplitude` against the repaired `braidedC4Amplitude`.

8. **Internal propagator denominator signs and missing `-i ε` in the braided 4-point correlator (Section 3.2, Eq. (3.23), `Algebraic_BV_Lambda_Minkowski_Marija.tex:820–822`)**
   - **Original expression**: writes `(E_a + E_b)² + (p_{az} + p_{bz})² - α_k² + m²` in all three channels.
   - **Discrepancy**: by Eq. (2.23) (L302) and L396, the Minkowski Feynman denominator is `(E_a + E_b)² - (p_{az} + p_{bz})² - α_k² - m² - i ε` (`braidedC4PropDenom`); both the longitudinal momentum and mass terms have reversed signs and `-i ε` is omitted.
   - **Formal refutation & repair**: [`Papers.arxiv_2604_28114.erratum_braidedC4_denom_ne`](Papers/arxiv_2604_28114/BraidedCorrelators.lean) separates `braidedC4PropDenom` from `braidedC4PaperDenom` for all `ε > 0`, exhibits an on-shell point where the true massless real part vanishes while the paper denominator equals `4 ≠ 0`, and exhibits a conserved 4-momentum configuration where the paper 3-channel radial integral has `Im = 0`, `Re > 0` whereas the true Feynman-propagator integral has `Im > 0`, separating `braidedC4Amplitude` from `braidedC4PaperAmplitude`.
