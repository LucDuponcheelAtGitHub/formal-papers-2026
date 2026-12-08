# Formalization of `arxiv-2608.04900`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of:

> Seongchan Lee and Ilmun Kim, *A Sharper Hoeffding Bound for Weighted Sums of Exchangeable Random Variables* (`Revision1/Arxiv/Arxiv.tex`).

## Source & Attribution

- **Title**: *A Sharper Hoeffding Bound for Weighted Sums of Exchangeable Random Variables*
- **Author(s)**: Seongchan Lee, Ilmun Kim
- **Copyright**: Copyright © 2026 Seongchan Lee, Ilmun Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04900 (`arXiv:2608.04900v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

- **Euclidean weight geometry**: `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin N)` (`PiLp 2`), with zero-padding `Papers.arxiv_2608_04900.zeroPad`, zero-sum orthogonal submodule `Papers.arxiv_2608_04900.onesOrthSubmodule` (`(ℝ ∙ onesVec N)ᗮ`), and orthogonal projection `Papers.arxiv_2608_04900.projOnesOrth` (identified with `Submodule.starProjection`).
- **Exchangeability & probability laws**: Measure-theoretic probability spaces `(Ω, μ)` (`[IsProbabilityMeasure μ]`), Layer 2 `TauCeti.Probability.ExchangeableFamily μ X` (bridged via `exchangeableFamily_fin_iff_map_perm` to joint-distribution permutation invariance under `Equiv.Perm (Fin N)` and via `exchangeableFamily_of_exchangeableAt` to `TauCeti.Probability.ExchangeableAt`), `TauCeti.Probability.hypergeometricMeasure N K m`, `ProbabilityTheory.HasLaw`, and `ProbabilityTheory.HasSubgaussianMGF`.
- **Symmetric polynomials & asymptotics**: `MvPolynomial.esymm (Fin N) ℝ k`, `harmonic N`, `Real.eulerMascheroniConstant`, and `Asymptotics.IsBigO` / `Asymptotics.IsTheta` along `Filter.atTop`.

## Module Overview & Source Correspondence

| Module | Source Items Covered | Key Declarations (`namespace Papers.arxiv_2608_04900`) |
|:--- |:--- |:--- |
| `GammaFactor.lean` | Section 2 notation & harmonic comparison; Theorem 1 & Section 3 (closed form and asymptotics of $\Gamma_N$); Lemma 5 | `zeroPad`, `onesVec`, `onesOrthSubmodule`, `projOnesOrth`, `sampleMean`, `gammaTerm`, `gammaN`, `strictMonoOn_gammaTerm`, `gammaN_of_even`, `gammaN_of_odd`, `gammaN_eq_closedForm`, `gammaN_asymptotic`, `barberEps`, `one_add_barberEps_asymptotic`, `barberEps_isBigO_log_div`, `gammaN_two_eq_one_add_barberEps`, `gammaN_lt_one_add_barberEps` |
| `TwoLevel.lean` | Lemma 2; Lemma 3; Proposition 2; Eq. (2) (two-level gap formula) | `cubicNodalPoly`, `cubicNodalDeriv`, `sum_derivWithin_div_cubicNodalDeriv_sq_pos`, `sum_deriv_div_cubicNodalDeriv_sq_pos`, `sphereSection3`, `symmExpObj`, `not_isMaxOn_symmExpObj_of_injective`, `eq_coord_of_isMaxOn_symmExpObj`, `exists_isMaxOn_symmExpObj_eq_coord`, `zeroSumSphere`, `sliceLogMGF`, `card_image_le_two_of_isMaxOn_sliceLogMGF`, `exists_isMaxOn_sliceLogMGF_card_image_le_two`, `exists_two_level_decomp_of_card_image_le_two` |
| `HypergeometricMGF.lean` | Lemma 1; centered hypergeometric CGF $\psi_{N,k,m}$ (Remark 1); Lemma 4 | `hoeffding_mgf_le`, `hypergeomVarFactor`, `hypergeomCenteredCGF`, `exp_hypergeomCenteredCGF`, `hypergeomCenteredCGF_comm`, `hypergeomCenteredCGF_sub_self`, `log_integral_powersetCard_card_inter_eq_hypergeomCenteredCGF`, `hypergeomCenteredCGF_le`, `hypergeometricMeasure_mgf_le_varFactor`, `HasLaw.cgf_hypergeometric_centered_le` |
| `ExchangeableHoeffding.lean` | Exchangeability bridges; Slice inequality (Eq. (1)); Theorem 1; Corollary 1 | `exchangeableFamily_fin_iff_map_perm`, `exchangeableFamily_of_exchangeableAt`, `exists_hypergeomCenteredCGF_ge_sliceLogMGF`, `sliceLogMGF_le_gammaN`, `mgf_weighted_exchangeable_le_of_slice_bound`, `mgf_weighted_exchangeable_le_gammaN`, `hasSubgaussianMGF_weighted_exchangeable`, `gammaN_sub_one_isBigO_inv`, `measureReal_weighted_exchangeable_ge_le`, `measure_weighted_exchangeable_ge_le` |
| `HammingSlice.lean` | Uniform $\pm 1$ Hamming-slice law; two-level MGF realization (Remark 1); Section 4.1 indicator moments/covariances & second-order MGF variance bound | `sliceSignVec`, `hammingSliceFinset`, `hammingSliceMeasure`, `exchangeableFamily_hammingSliceMeasure`, `twoLevelZeroSumVec`, `mgf_hammingSliceMeasure_twoLevelZeroSumVec`, `hammingSlice_indicator_var`, `hammingSlice_indicator_cov`, `integral_sq_hammingSliceMeasure_linear`, `integral_sq_le_of_mgf_exp_le`, `sliceVarFactor` |
| `OptimalConstant.lean` | Optimal constant $C_N^\star$ (`IsLeast` & universe bridges); Remark 1 ($C_N^\star = \mathcal{V}_N$); Proposition 1; $N = 4$ non-i.i.d. benchmark | `exchangeableMGFConsts`, `optimalInflationConst`, `isLeast_optimalInflationConst`, `mgf_weighted_exchangeable_le_optimalInflationConst`, `measureReal_weighted_exchangeable_ge_le_optimal`, `hypergeomVariationalConst`, `optimalInflationConst_eq_hypergeomVariationalConst`, `optimalInflationConst_ge_of_even`, `optimalInflationConst_ge_of_odd`, `optimalInflationConst_ge_parity`, `lowerBoundRemSeq`, `optimalInflationConst_ge_one_add_inv`, `optimalInflationConst_sub_one_isTheta_inv`, `benchmark_four_summary` |

## Formalization Notes

- **Fidelity & Axioms**: All 9 theorem-like statements (Theorem 1, Corollary 1, Proposition 1, Proposition 2, and Lemmas 1–5) as well as Remark 1's hypergeometric variational identity $C_N^\star = \mathcal{V}_N$ are formalized faithfully with complete proofs depending only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). There are no mathematical divergences from the source paper.
- **Total-function conventions**: Following Section 2's $N \ge 2$ convention, `gammaN` and `hypergeomVariationalConst` are defined for all $N : \mathbb{N}$ by returning $0$ when $N < 2$, and all main theorems explicitly assume `2 ≤ N`.

## Related formalizations

- **Companion Lean formalization (Seongchan Lee, Ilmun Kim)** ([https://github.com/statchan1106/exchangeable-hoeffding-lean](https://github.com/statchan1106/exchangeable-hoeffding-lean)) — Original Lean formalization referenced in arXiv:2608.04900; this Lean 4 package is an independent AI-generated formalization from the paper.
