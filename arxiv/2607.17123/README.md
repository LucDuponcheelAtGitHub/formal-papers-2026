# Lean 4 Formalization of `arXiv:2607.17123v1`: A Modular Form Proof of the Irrationality of $\zeta(3)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pang Ern Thang's paper *A Modular Form Proof of the Irrationality of $\zeta(3)$* (`arXiv:2607.17123v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Source & Attribution

- **Title**: *A Modular Form Proof of the Irrationality of $\zeta\left(3\right)$*
- **Author(s)**: Pang Ern Thang
- **Copyright**: Copyright © 2026 Pang Ern Thang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17123 (`arXiv:2607.17123v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- Every theorem and definition in `Papers/arxiv-2607.17123/` is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- A minor discrepancy in `main__2_.tex:719` (`F ∈ S_4(Γ₁(6))`) is formally refuted on the genuine carrier (`aperyFGamma1_not_cuspForm`, constant terms `-2/3` at cusp `1/2` and `3/2` at cusp `1/3`) and repaired downstream using the exact constant term `-2/3 ≠ 0` at `1/2`; see [Formalization Notes](#formalization-notes).
- The two domain-coloring visualizations (`modularform6.pdf`, `modularform6gamma0.pdf`) are illustrative plots rather than mathematical claims; Figures 1 and 4 (region I and its image under $t$) are formalized geometrically in the `RegionI*` modules.

## Module Map

| Module | Source Section (`main__2_.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_17123.BeukersCriterion` | §1 (L94–124): Branching value & Prop. 1.2 | `IsBranchingValue`, `lcmUpto_eventually_le_exp`, `beukers_irrationality_criterion`, `beukers_irrationality_criterion_one_of_radius_eq` |
| `Papers.arxiv_2607_17123.EichlerFricke` | §1 (L126–165): Prop. 1.3 | `eichlerL`, `eichlerSeries`, `eichlerH`, `eichlerD`, `eichlerFricke_relation`, `eichlerL_eq_modularForm_L` |
| `Papers.arxiv_2607_17123.ModularFunctions` | §2 (L167–196, L370–383, L632–699) | `modularForm_Gamma_iff`, `IsModularFunction`, `map_sl2zToPSL2R_Gamma1_six_eq_Gamma0_six`, `cuspInfty`/`cuspZero`/`cuspHalf`/`cuspThird`, `stabilizer_Gamma0_six_eq_bot`, `fricke6`, `w2Smul` |
| `Papers.arxiv_2607_17123.HauptmodulY` | §2 (L331–387): Prop. 2.3 | `yMod`, `yMero`, `degree_yMero`, `yBiholomorph`, `yMod_fricke6`, `yMod_w2Smul` |
| `Papers.arxiv_2607_17123.ModularParamT` | §2 (L388–397, L636–697, L739) | `tMod`, `tProdQ`, `tSeriesZ`, `tFormalCoordZ`, `tMod_eq_yMod`, `tMod_fricke6`, `tMod_w2Smul`, `tMod_eq_tProdQ`, `tMod_sq_eq_discriminant`, `hasFPowerSeriesOnBall_tProdQ` |
| `Papers.arxiv_2607_17123.AperyForms` | §2 (L708–738): Forms $F, E, f, H$ & non-cuspidality of $F$ | `aperyF`, `aperyFGamma1_not_cuspForm`, `constantTermAt_cuspHalfSL_aperyF`, `aperyE`, `eichlerL_aperyF_three`, `eichlerL_aperyF_two`, `aperyEichlerF`, `aperyH`, `aperyH_fricke6`, `iterate_normalizedDeriv_aperyEichlerF` |
| `Papers.arxiv_2607_17123.RegionIGeometry` | §2 (L398–706): Prop. 2.4 & Fig. 4 geometry | `regionI`, `regionII`, `reflUHP`, `matB`, `T_mul_matB_inv_eq`, `tauZero`, `tauOne`, `tMod_tauZero`, `tMod_tauOne`, `tMod_tendsto_infty_at_half` |
| `Papers.arxiv_2607_17123.RegionIMap` | §2 (L398–706): Prop. 2.4 univalence & bijection | `im_smul_lt_of_mem_regionI_union_regionII`, `im_fricke6_smul_lt_of_mem_regionI_union_regionII`, `tMod_bijOn_regionI`, `tMod_bijOn_regionII`, `deriv_tMod_comp_ofComplex_ne_zero` |
| `Papers.arxiv_2607_17123.RegionIBoundary` | §2 (L398–706): Inverse sections & boundary rays | `sI`, `sII`, `tauZero_unique_in_closure_regionI`, `sI_tendsto_tauZero`, `qParam_sI_tendsto_zero`, `tProdQ_surj`, `arcTau`, `exists_arcTau_tMod_eq`, `exists_imagUpper_tMod_eq`, `halfRay`, `exists_halfRay_tMod_eq` |
| `Papers.arxiv_2607_17123.AperySeries` | §2 (L739, L743–748): Formal $t$-series & denominators | `qSeriesZ`, `aperyF0SeriesR`, `aperyF1SeriesR`, `aperyHSeriesC`, `coeff_aperyF0SeriesR_den_dvd`, `coeff_aperyF1SeriesR_den_dvd`, `qLocInv`, `exists_ball_hasSum_aperyHSeriesC`, `exp_three_lt_tauOne_val` |
| `Papers.arxiv_2607_17123.AperyContinuation` | §2 (L740–742): Branching & continuation | `isBranchingValue_tProdQ_iff`, `aperyHCont`, `analyticOnNhd_aperyHCont`, `le_radius_aperyHSeriesC` |
| `Papers.arxiv_2607_17123.AperyNonExtension` | §2 (L741): Non-extension past $(\sqrt{2}+1)^4$ | `not_lt_radius_aperyHSeriesC` |
| `Papers.arxiv_2607_17123.AperyTheorem` | §2 (L711–749): Theorem 2.5 (Apéry's Theorem) | `radius_aperyHSeriesC`, `infinite_coeff_ne_zero_aperyHSeries`, `irrational_re_riemannZeta_three`, `irrational_tsum_inv_cube`, `irrational_tsum_one_div_cube`, `apery_riemannZeta_three_not_rat` |

Root umbrella module: `Papers/arxiv-2607.17123.lean` (re-exports all 13 submodules above).

## Formalization Notes

This document records discrepancies discovered while formalizing Pang Ern Thang's *A Modular Form Proof of the Irrationality of $\zeta(3)$* (`arXiv:2607.17123v1`, `main__2_.tex`) in Lean 4.

### 1. Non-Cuspidality of $F$ at Cusps $1/2$ and $1/3$

- **Location**: `main__2_.tex:719` (`arXiv:2607.17123v1`), Section 2 (Proof of Theorem 2.5, Apéry's theorem).
- **Source claim**: The paper states that the weight-$4$ modular form
  $$40 F(\tau) = E_4(\tau) - 36 E_4(6\tau) - 28 E_4(2\tau) + 63 E_4(3\tau)$$
  belongs to $S_4(\Gamma_1(6))$, the space of weight-$4$ cusp forms for $\Gamma_1(6)$.
- **Actual behavior**: While $F \in M_4(\Gamma_0(6)) \subseteq M_4(\Gamma_1(6))$ vanishes at the cusps $\infty$ (`1`) and $0$ (`ModularGroup.S`), it does **not** vanish at the other two cusps $1/2$ and $1/3$ of $X_1(6) = X_0(6)$:
  - Constant term at $\infty$: `constantTermAt_one_aperyF = 0` (`AperyForms.lean`).
  - Constant term at $0$: `constantTermAt_S_aperyF = 0` (`AperyForms.lean`).
  - Constant term at $1/2$ (`cuspHalfSL = !![1, 0; 2, 1]`): `constantTermAt_cuspHalfSL_aperyF = -2 / 3` (`AperyForms.lean`).
  - Constant term at $1/3$ (`cuspThirdSL = !![1, 0; 3, 1]`): `constantTermAt_cuspThirdSL_aperyF = 3 / 2` (`AperyForms.lean`).
- **Lean disproofs (standard Lean axioms)**:
  - `Papers.arxiv_2607_17123.aperyF_not_mem_cuspFormSubmodule_Gamma0` (`AperyForms.lean`)
  - `Papers.arxiv_2607_17123.aperyFGamma1_not_cuspForm` (`AperyForms.lean`)
- **Downstream impact and repair**: All downstream results remain true. The $L$-function identity `eichlerL_aperyF_eq`, Eichler–Fricke relation `eichler_fricke_aperyEichlerF`, and Beukers' denominator bounds require only $F \in M_4(\Gamma_0(6))$ with vanishing constant term at $\infty$ and the Fricke transformation law `aperyF_fricke6`. For the non-extension step (`AperyNonExtension.lean`, `not_lt_radius_aperyHSeriesC`), the identity `T * matB⁻¹ = cuspHalfSL * T⁻³ * cuspHalfSL⁻¹` plus Bol's identity turns any hypothetical extension of `aperyHSeriesC` past $t_2 = (\sqrt{2}+1)^4$ into periodicity of `D^[2] (g ∣[-2] cuspHalfSL)` along $\tau \mapsto \tau + 3$, forcing the horizontal integral $\int_0^3 (F \mid_4 \mathrm{cuspHalfSL})(x + iy)\,dx = 0$; taking $y \to \infty$ gives $3 \cdot (-2/3) = -2 = 0$, a contradiction directly from the nonzero constant term `-2/3 ≠ 0` (`aperyF_slash_cuspHalfSL_tendsto_const`).

### 2. Provenance Note on Beukers (1987) Formula (`main__2_.tex:393, 397`)

- **Location**: `main__2_.tex:393, 397` (`arXiv:2607.17123v1`), Section 2.
- **Note**: The source paper itself flags and corrects an earlier erratum in Beukers (1987), using the true exponent `+12` (rather than `-12`) on $(1 - q^{6n+5})^{12}$ in `eqn: beukers formula for t`. Thus `arXiv:2607.17123v1` is already correct on this point, and our formalization (`ModularParamT.lean`, `tProdQ`) follows `arXiv:2607.17123v1` directly.
