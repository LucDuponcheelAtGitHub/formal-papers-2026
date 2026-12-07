# HRT counterexamples with exponential tails (`arXiv:2608.13539`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *HRT counterexamples with exponential tails* by John Jasper and
Dustin G. Mixon (`hrt_exp.tex`, `arXiv:2608.13539`).

## Source & Attribution

- **Title**: *HRT counterexamples with exponential tails*
- **Author(s)**: John Jasper, Dustin G. Mixon
- **Copyright**: Copyright © 2026 John Jasper, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13539 (`arXiv:2608.13539v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled statements in `hrt_exp.tex` are formalized without
gaps, missing cases, or `sorry`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The umbrella module `Papers.arxiv_2608_13539` re-exports
every formalized component:

- The Heil–Ramanathan–Topiwala conjecture (`HRTConjecture`), the Roumieu Gelfand–Shilov class
  `S_1^1(ℝ)` (`IsGelfandShilovS11`), and Diophantine pairs (`IsDiophantinePair`), including the
  explicit cubic witness `(2^(1/3), 2^(2/3))` (`isDiophantinePair_cbrtTwo_cbrtFour`).
- The vector-Zak transform (`vectorZak`), smooth/strip-holomorphic sections and multipliers,
  Schwartz bijection and strip-analytic `S_1^1(ℝ)` regularity (`lem:analytic-zak`), and
  time-frequency shift intertwining (`lem:lattice-action`, `lem:irrational-action`) lifted to
  `L²(ℝ, ℂ)`.
- The explicit compactly supported smooth window `initWindow` with unit-norm vector-Zak
  transform, its Gaussian smoothing `chiEps`, analytic unit-norm section `FSharp`, and rank-1
  strip-holomorphic multiplier `ASharp`.
- Uniform Fourier approximation by finite linear combinations of half-lattice modes `L_{m,n}` on
  complex strips (`prop:density`), Banach fixed-point construction of the invariant-line section
  `F^♭` and periodic scalar `q` (`lem:invariant-line`), and small-divisor Fourier rescaling
  (`lem:scalar`).
- The transform-domain theorem (`thm:transform`), main dependence theorem (`thm:main`), explicit
  Gelfand–Shilov HRT counterexample (`exists_gelfandShilovS11_hrt_counterexample`), and refutation
  `not_hrtConjecture : ¬ HRTConjecture`.

## Source-to-Module Mapping

| Source location | Mathematical content | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1, 2.1 (`eq.ZnX`) | `HRT`, `S_1^1(ℝ)`, Diophantine pairs, Pauli matrices, `Ω_ρ` | `Papers/arxiv_2608_13539/Foundations.lean` | `HRTConjecture`, `IsGelfandShilovS11`, `IsDiophantinePair`, `isDiophantinePair_cbrtTwo_cbrtFour`, `pauliZ`, `pauliX`, `omegaStrip`, `stripNorm` |
| Section 2.1, 2.3 (`eq:Lmn`) | Strip identity principle, vector-Zak algebra, `L_{m,n}` | `Papers/arxiv_2608_13539/ZakTransformBase.lean` | `vectorZak`, `IsVectorZakSection`, `IsVectorZakMultiplier`, `IsStripHoloSection`, `IsStripHoloMultiplier`, `vectorZakMode` |
| Section 2.2–2.3 (`lem:analytic-zak`, `lem:lattice-action`, `lem:irrational-action`) | Schwartz bijection, `S_1^1(ℝ)` regularity, `π` intertwining | `Papers/arxiv_2608_13539/ZakTransform.lean` | `vectorZakInv`, `existsUnique_schwartz_vectorZak_eq`, `isGelfandShilovS11_of_stripHolo`, `vectorZak_timeFreqShiftFun_halfInt`, `vectorZak_timeFreqShiftFun`, `timeFreqShiftLp_eq_sum_of_vectorZak_eq` |
| Section 3.1 (`eq:horizontal-gaussian-decay`, `eq.Anatural`) | Smooth unit-Zak window `f_0`, Gaussian `χ_ε`, `F^#`, rank-1 `A^#` | `Papers/arxiv_2608_13539/Step1Sharp.lean` | `initWindow`, `norm_vectorZak_initWindow`, `chiEps`, `FSharpHolo`, `FSharp`, `ASharpHolo`, `ASharp`, `mulVec2_ASharp_FSharp` |
| Section 3.2.1 (`prop:density`) | Frobenius basis `{L_{p,q}}`, uniform mode density | `Papers/arxiv_2608_13539/Step2Density.lean` | `vectorZakModeDualC`, `matrix_eq_sum_vectorZakModeC`, `exists_finite_mode_approx_of_holoExt`, `prop_density` |
| Section 3.2.2 (`lem:invariant-line`) | Kernel Banach space and contraction fixed point | `Papers/arxiv_2608_13539/Step2FixedPoint.lean` | `SectionKerSpace`, `lem_invariant_line` |
| Section 3.3 (`lem:scalar`) | Small-divisor estimate and periodic scalar rescaling | `Papers/arxiv_2608_13539/Step3Scalar.lean` | `isDiophantinePair_double_snd`, `diophantine_norm_one_sub_cexp_ge`, `exists_scalar_holo_eq` |
| Section 1, 2.4, 3 (`thm:transform`, `thm:main`, HRT refutation) | Main theorems, explicit `S_1^1(ℝ)` counterexample, `¬ HRTConjecture` | `Papers/arxiv_2608_13539/Main.lean` | `thm_transform`, `thm_main`, `exists_gelfandShilovS11_hrt_counterexample`, `not_hrtConjecture`, `thm_transform_cbrtTwo_cbrtFour` |
| Umbrella export | Public re-export of all paper modules | `Papers/arxiv_2608_13539.lean` | `Papers.arxiv_2608_13539` |
