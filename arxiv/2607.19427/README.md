# Integral magneticity of the level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`, July 20, 2026). All declarations are placed strictly inside `namespace Papers.arxiv_2607_19427`.

## Source & Attribution

- **Title**: *Integral magneticity of the level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction*
- **Author(s)**: Alex Shvets
- **Copyright**: Copyright © 2026 Alex Shvets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19427 (`arXiv:2607.19427v1`, July 20, 2026); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, and corollary in Sections 1–8 of `arXiv:2607.19427v1` (including the specialized Rademacher–Ramanujan higher-level theta-lift formula, which the formalization proves directly rather than invoking as an external axiom) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The Section 8 initial $q$-expansions of $C_4, C_{6a}, C_{6b}$ and their integral primitives $D^{-1} C_4, D^{-2} C_{6a}, D^{-2} C_{6b}$ through $q^5$ are verified directly in `Main.lean`. (Section 9 also describes an external proof-independent Python numerical check script, which is not part of the mathematical proof and is not included in the source tarball.)

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §1–§2 definitions, $\Gamma_0(2)$ forms, Sturm bound, formal $q$-series & $D, U_2$ | `tFun`, `JFun`, `HFun`, `uFun`, `TcalFun`, `C4Fun`, `C6aFun`, `C6bFun`, `sturm_bound_Gamma0_two`, `DSeries`, `U2Series`, `c4Coeff`, `c6aCoeff`, `c6bCoeff` |
| `Dictionary.lean` | §2: `prop:dictionary`, `cor:collapse`, Fricke data | `normalizedDeriv_tFun`, `DSeries_tSeriesInt`, `JMod_sq_eq`, `E4Level2_eq`, `E6Level2_eq`, `HSeriesRat_eq_hypergeometric`, `C4Fun_eq_collapse`, `C6aFun_eq_collapse`, `C6bFun_eq_collapse`, `C4SeriesInt`, `C6aSeriesInt`, `C6bSeriesInt`, `frickeSlash_six_TcalFun` |
| `WeightFour.lean` | §3: `prop:C4primitive`, `lem:pairwise`, `cor:C4done` | `hasDerivAt_PcalAnalytic`, `PcalC4SeriesInt`, `DSeries_PcalC4SeriesInt`, `pairwise_uBinom_dvd`, `dvd_C4SeriesInt_coeff`, `exists_int_c4Coeff_eq_mul` |
| `WeilTheta.lean` | §4 (Part 1): $(\mathbb{Z}/4\mathbb{Z}, Q)$ Weil representation & $\boldsymbol{\theta}$ | `weilMatrix`, `thetaComp`, `thetaComp_T`, `thetaComp_S`, `thetaComp_transform` |
| `VectorForms.lean` | §4 (Part 2): $A_0, A_1, A_2$, $\mathcal{P}_0, \mathcal{P}_2$, $2$-integrality, `lem:first-P-coeff` | `serreHalf`, `A0Vec`, `A1Vec`, `A2Vec`, `Pcal0Vec`, `Pcal2Vec`, `a0Coeff`, `a2Coeff`, `a0Coeff_two_integral`, `a2Coeff_two_integral`, `a0Coeff_one_one`, `a2Coeff_one_one` |
| `WeilVanishing.lean` | §4 (Part 3): $S_{7/2}(\rho_2^*) = 0$ and negative-weight vanishing | `eq_zero_of_isDualWeilCuspFormSevenHalves`, `eq_zero_of_negThreeHalves_weil_bounded` |
| `MaassPoincareSeries.lean`, `MaassPoincareShadow.lean`, `MaassPoincare.lean` | §4 (Part 3): genuine Maass–Poincaré series $P_{-3/2,8,0}, P_{-3/2,4,2}$, `prop:Pexplicit` | `maassPoincare0Vec`, `maassPoincare2Vec`, `mdifferentiable_maassPoincare0Vec`, `mdifferentiable_maassPoincare2Vec`, `Pcal0Vec_eq_maassPoincare0Vec`, `Pcal2Vec_eq_maassPoincare2Vec` |
| `CMOrbits.lean` | §5 (Part 1): `lem:CM-orbits`, `lem:F-fricke`, local poles | `QcalLevel2`, `QcalLevel2_neg_eight_zero_eq_orbit`, `QcalLevel2_neg_four_two_eq_orbit`, `F8Form`, `F4Form`, `frickeSlash_F8Form`, `frickeSlash_F4Form`, `tendsto_sub_alpha8_cube_mul_F8Form`, `tendsto_sub_alpha4_cube_mul_F4Form` |
| `CMLipschitz.lean` | §5 (Part 2): Lipschitz $q$-expansions and cusp vanishing | `besselFactor`, `cmInnerSum`, `cmFourierCoeff`, `F8Coeff`, `F4Coeff`, `hasSum_F8Form`, `hasSum_F4Form`, `tendsto_F8Form_atImInfty`, `tendsto_F4Form_atImInfty` |
| `CMRational.lean` | §5 (Part 3): rational-shape and residue reduction | `uFun_alpha8`, `JFun_alpha4`, `uFun_alpha4`, `F8Form_eq_rational_shape`, `F4Form_eq_rational_shape`, `F8Form_eq_neg_sixtyFour_C6aFun_of_first_coeff`, `F4Form_eq_F4Coeff_one_mul_C6bFun` |
| `RademacherKernel.lean`, `RademacherBounds.lean`, `Rademacher.lean` | §6 (Part 1): Farey dissection and Rademacher–Kloosterman expansion | `rademacherRamanujanTerm`, `hasSum_rademacher_of_mockVec`, `hasSum_rademacher_a0Coeff`, `hasSum_rademacher_a2Coeff` |
| `CMIdentification.lean` | §5–§6: `prop:lift-formula`, `thm:CM-identification`, `cor:odd` | `prop_lift_formula_of_rademacher`, `prop_lift_formula_F8`, `prop_lift_formula_F4`, `F8Coeff_one`, `F4Coeff_one`, `F8Form_eq_neg_sixtyFour_C6aFun`, `F4Form_eq_thirtyTwo_C6bFun`, `odd_prime_magneticity_c6a`, `odd_prime_magneticity_c6b` |
| `DyadicBranch.lean`, `DyadicContraction.lean` | §7: degree-two modular equation, `thm:U2`, `cor:dyadic` | `branchPowerSumPoly`, `U2_Tcal_t_u_pow`, `U2_image_FcalSeriesPadic_subset`, `two_pow_dvd_coeff_C6aSeriesInt`, `two_pow_dvd_coeff_C6bSeriesInt` |
| `Main.lean` | §1 & §8: `thm:main` (`eq:main`) and initial data through $q^5$ | `dvd_C6aSeriesInt_coeff`, `dvd_C6bSeriesInt_coeff`, `PcalC6aSeriesInt`, `PcalC6bSeriesInt`, `integral_magneticity_level_two_k3_packet`, `C4SeriesInt_coeffs_le_five`, `C6aSeriesInt_coeffs_le_five`, `C6bSeriesInt_coeffs_le_five` |
