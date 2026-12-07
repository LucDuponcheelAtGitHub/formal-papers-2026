# The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$ (`arXiv:2605.10469v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantinos Bampouras and Adrián Llinares, *"The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$"* (`arXiv:2605.10469v1`, English original).

## Source & Attribution

- **Title**: *The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$*
- **Author(s)**: Konstantinos Bampouras, Adrián Llinares
- **Copyright**: Copyright © 2026 Konstantinos Bampouras, Adrián Llinares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10469 (`arXiv:2605.10469v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, and corollary in Arxiv_NormBH4.tex is formalized and proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture axioms. All declarations live inside `namespace Papers.arxiv_2605_10469` on the canonical `Complex.DiskHardySpace` carrier (`PaperLib`).

In Section 4, Shargorodsky's theorem that the essential norm of the backward shift on $H^p$ equals its operator norm (`MR4169308`, Theorem 5.1) is proved from first principles for all $1 \le p < \infty$ (`essentialNorm_backwardShiftCLM`), iterate-norm monotonicity `norm_backwardShiftCLM_pow_mono` is proved for all $1 \le p < \infty$, and the Riesz projection norm and iterate limit (`eqn:Riesz`) together with Corollary 4.2 are proved at $p = 4$ (`rieszProjectionFour`, `norm_rieszProjectionFour`, `one_div_sin_pi_div_four`, `tendsto_norm_backwardShiftCLM_four_pow`, `norm_backwardShiftCLM_four_pow_bounds`).

## Module Map

- [Papers/arxiv-2605.10469.lean](Papers/arxiv_2605_10469/): top-level umbrella importing all seven submodules.
- [Basic.lean](Papers/arxiv_2605_10469/Basic.lean): golden ratio identities (`Real.goldenRatio`), `forwardShiftCLM`, `backwardShiftCLM`, shift operator algebra (`B ∘ S = id`, `S (B f) = f - f(0)`), Taylor coefficient shifts, and boundary $L^p$ identities.
- [Embeddings.lean](Papers/arxiv_2605_10469/Embeddings.lean): bounded inclusion `toHardyTwo : H^4 →L H^2`, pointwise products `mulToHardyTwo` and squares `sqToHardyTwo` (`‖f^2‖_2 = ‖f‖_4^2`), $L^2(\mathbb{T})$ pairing `hardyTwoInner`, Cauchy–Schwarz equality characterization, `⟨S u, v⟩ = ⟨u, B v⟩`, and Parseval/Fourier series expansion.
- [InnerFunctions.lean](Papers/arxiv_2605_10469/InnerFunctions.lean): lift `innerToDiskHardy` of `Complex.IsDiskInnerFunction` to `DiskHardySpace p`, Poisson-integral unimodular boundary characterization, cubic decomposition `hardyTwoInner_sq_self_eq`, `‖B I‖_4^4 = 1 - |I(0)|^4` (`eqn:NormInner`), and `⟨B^2 I, (B I)^2⟩`.
- [UpperBound.lean](Papers/arxiv_2605_10469/UpperBound.lean): $\ell^2$-to-$H^2$ construction, Lemma 2.1 (`cubicBound` and `cubicBound_eq_iff`, `eqn:CubicBound`), non-contractivity `one_lt_norm_backwardShiftCLM_four`, and Theorem 2.2 (`upperBound_norm_backwardShiftCLM_four`, `norm_backwardShiftCLM_four_pow_le`, `norm_backwardShiftCLM_four_le`).
- [Extremals.lean](Papers/arxiv_2605_10469/Extremals.lean): elementary Blaschke factors as inner functions (`isDiskInnerFunction_diskBlaschkeFactor`), extremal norm verification (`extremal_norm_backwardShiftCLM_four_of_inner`), Lemma 3.1 (`backwardShiftCLM_four_isNormAttaining`), Corollary 3.2 (`extremal_backwardShiftCLM_four_iff`), and Theorem 1.1 (`norm_backwardShiftCLM_four`, `norm_backwardShiftCLM_four_apply_le`, `norm_backwardShiftCLM_four_apply_eq_iff`).
- [EssentialNorm.lean](Papers/arxiv_2605_10469/EssentialNorm.lean): isometric power composition operator `compPow`, weak nullity of monomials against compact operators (`tendsto_norm_comp_monomial_zero`), rotation subharmonicity, and Shargorodsky's theorem (`essentialNorm_backwardShiftCLM`).
- [Iterates.lean](Papers/arxiv_2605_10469/Iterates.lean): Corollary 4.1 (`essentialNorm_backwardShiftCLM_four`), iterate-norm monotonicity (`norm_backwardShiftCLM_pow_mono`), algebraic Hollenbeck–Verbitsky two-square SOS bound (`norm_backwardShiftCLM_four_pow_apply_le`), Corollary 4.2 (`norm_backwardShiftCLM_four_pow_bounds`), construction and exact norm of `rieszProjectionFour` (`‖P_+‖_4 = 1/sin(π/4) = √2`), and `‖B^n‖_4 → √2` (`tendsto_norm_backwardShiftCLM_four_pow`).

## Result Correspondence

| Source item (`Arxiv_NormBH4.tex`) | Lean declaration (`Papers.arxiv_2605_10469`) | Module |
|:--- |:--- |:--- |
| §1 (`61–73`), `‖B f‖_p = ‖f - f(0)‖_p` | `backwardShiftCLM`, `norm_backwardShiftCLM_eq` | [Basic.lean](Papers/arxiv_2605_10469/Basic.lean) |
| §1 (`73`), `⟨S u, v⟩ = ⟨u, B v⟩` | `hardyTwoInner_forwardShiftCLM_left` | [Embeddings.lean](Papers/arxiv_2605_10469/Embeddings.lean) |
| §1 (`97`), `φ^2 = φ + 1` identities | `one_lt_goldenRatio`, `goldenRatio_extremal_identities` | [Basic.lean](Papers/arxiv_2605_10469/Basic.lean) |
| Theorem 1.1 (`thm:NormH4`, `99–109`) | `norm_backwardShiftCLM_four`, `norm_backwardShiftCLM_four_apply_le`, `norm_backwardShiftCLM_four_apply_eq_iff` | [Extremals.lean](Papers/arxiv_2605_10469/Extremals.lean) |
| Lemma 2.1 (`lemma` / `eqn:CubicBound`, `121–174`) | `cubicBound`, `cubicBound_eq_iff` | [UpperBound.lean](Papers/arxiv_2605_10469/UpperBound.lean) |
| Theorem 2.2 (`thm:UpperBound`, `176–245`) | `upperBound_norm_backwardShiftCLM_four`, `norm_backwardShiftCLM_four_pow_le`, `norm_backwardShiftCLM_four_le` | [UpperBound.lean](Papers/arxiv_2605_10469/UpperBound.lean) |
| §2 (`209`), cubic decomposition of `⟨f^2, f⟩` | `hardyTwoInner_sq_self_eq` | [InnerFunctions.lean](Papers/arxiv_2605_10469/InnerFunctions.lean) |
| §2 (`227`), `1 < ‖B‖_4` | `one_lt_norm_backwardShiftCLM_four` | [UpperBound.lean](Papers/arxiv_2605_10469/UpperBound.lean) |
| Lemma 3.1 (`lem:NormAttaining`, `254–280`) | `backwardShiftCLM_four_isNormAttaining`, `isDiskInnerFunction_diskBlaschkeFactor` | [Extremals.lean](Papers/arxiv_2605_10469/Extremals.lean) |
| Eq. `eqn:NormInner` (`267`) | `norm_backwardShiftCLM_four_inner` | [InnerFunctions.lean](Papers/arxiv_2605_10469/InnerFunctions.lean) |
| Corollary 3.2 (`282–317`) | `extremal_backwardShiftCLM_four_iff` | [Extremals.lean](Papers/arxiv_2605_10469/Extremals.lean) |
| §4 (`322`), Shargorodsky (`MR4169308` Thm. 5.1) | `essentialNorm_backwardShiftCLM` | [EssentialNorm.lean](Papers/arxiv_2605_10469/EssentialNorm.lean) |
| Corollary 4.1 (`324–326`) | `essentialNorm_backwardShiftCLM_four` | [Iterates.lean](Papers/arxiv_2605_10469/Iterates.lean) |
| §4 (`328`), iterate-norm monotonicity | `norm_backwardShiftCLM_pow_mono`, `le_norm_backwardShiftCLM_pow` | [Iterates.lean](Papers/arxiv_2605_10469/Iterates.lean) |
| Eq. `eqn:Riesz` at `p = 4` (`329–331`) | `rieszProjectionFour`, `norm_rieszProjectionFour`, `one_div_sin_pi_div_four`, `tendsto_norm_backwardShiftCLM_four_pow` | [Iterates.lean](Papers/arxiv_2605_10469/Iterates.lean) |
| Corollary 4.2 (`334–339`) | `norm_backwardShiftCLM_four_pow_bounds` | [Iterates.lean](Papers/arxiv_2605_10469/Iterates.lean) |
