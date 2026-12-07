# Gap spectra and densities of slow Fibonacci walks (`arXiv:2608.19886`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow
Fibonacci walks* (`arXiv:2608.19886`, `Manuscript.tex`).

All definitions, lemmas, propositions, theorems, and corollaries are formalized inside
`namespace Papers.arxiv_2608_19886` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms or megatheorems.

## Source & Attribution

- **Title**: *Gap spectra and densities of slow Fibonacci walks*
- **Author(s)**: Yaping Mao, Qinghong Zhao
- **Copyright**: Copyright © 2026 Yaping Mao, Qinghong Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19886 (`arXiv:2608.19886v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled definition, lemma, proposition, theorem, and corollary in
`Manuscript.tex` is proved unconditionally under standard Lean
axioms, reusing canonical shared definitions (`Nat.fib`, `Real.goldenRatio`, `Int.fract`,
`Nat.nth`, `MeasureTheory.volume`, `intervalIntegral`, `Mathlib.NumberTheory.AbelSummation`,
`ProbabilityTheory.lowerAsymptoticDensity`, `Dynamics.upperNaturalDensity`, and
`ProbabilityTheory.HasAsymptoticDensity`).

| Source item | Lean declaration(s) (`Papers.arxiv_2608_19886.*`) | Module |
| :--- | :--- | :--- |
| Canonical representations & CGS maximal-index theorem | `existsUnique_canonicalRep`, `maxSlowIndex_eq_canonicalIndex_add_one`, `isGoodPair_canonical`, `fibWalk_canonical_succ` | `Canonical.lean` |
| Lemma `lem:candidate` (i)–(ii) | `unique_cand_sol`, `aCand_cast_eq`, `bCand_cast_eq`, `canonicalIndex_eq_iff`, `LApprox_cand`, `tendstoUniformlyOn_LApprox`, `LLimit_det` | `Walks.lean`, `Canonical.lean`, `PhaseMap.lean` |
| Triangle criterion & phase map `Θ` | `mem_TcalOpen_iff`, `mem_Tcal_iff`, `thetaFn`, `thetaFn_continuousOn`, `thetaFn_image_Ioi`, `thetaFn_mul_phi_pow_four`, `thetaFn_mul_phi_inv_sq` | `PhaseMap.lean` |
| Lemma `lem:layer-coding` | `layer_coding_even`, `layer_coding_odd`, `layer_coding_even_nat`, `layer_coding_odd_sub_nat` | `LayerCoding.lean` |
| Lemma `lem:exact-shift` | `exact_shift`, `canonicalIndex_shift_eq` | `ExceptionalConfigs.lean` |
| Lemma `lem:finite-realization` | `exists_finite_realization` | `ReturnMap.lean` |
| Lemma `lem:return-map` | `firstReturnTime_case1`, `firstReturnTime_case2`, `firstReturnTime_case3`, `firstReturnTime_spec` | `ReturnMap.lean` |
| Lemma `lem:gap-blocks` | `blockA_occurs_down_up`, `blockB_occurs_down_up`, `blockC_occurs_down_up`, `gamma3_subset_inter`, `gamma4_subset_inter` | `GapBlocks.lean` |
| Lemma `lem:exceptional-configurations` | `occP1_eq`, `occP2_eq`, `occP3_eq`, `occP4_eq`, `occP5_eq`, `occP6_eq`, `small_types` | `ExceptionalConfigs.lean` |
| Lemma `lem:arithmetic-reduction` | `arithmetic_reduction_three`, `arithmetic_reduction_four` | `SmallSpectra.lean` |
| Lemma `lem:word-obstructions` | `word_obstructions_three_nine`, `word_obstructions_three_fifteen`, `word_obstructions_four_nine`, `word_obstructions_four_twelve`, `word_obstructions_four_fourteen`, `word_obstructions_four_fifteen` | `SmallSpectra.lean` |
| Theorem `thm:small-spectra` & Conjecture `conj:spectrum-symmetry` | `thm_small_spectra`, `downSpectrum_three_eq`, `upSpectrum_three_eq`, `downSpectrum_four_eq`, `upSpectrum_four_eq`, `downOccurrences_four_nine`, `upOccurrences_four_nine`, `not_spectrum_symmetry_conjecture` | `SmallSpectra.lean` |
| Phase profile `g_{ℓ, m}`, `P_{ℓ, m}`, cycle average | `localDensity`, `localDensity_lipschitz`, `phaseProfile`, `phaseProfile_continuousOn`, `phaseProfile_mul_phi_pow_four`, `phaseProfile_eq_cycle_average` | `PhaseProfile.lean` |
| Proposition `prop:finite-profile` | `localDensity_piecewise_affine`, `phaseProfile_piecewise_rational_algebraic_fund`, `phaseProfile_piecewise_rational_algebraic` | `FiniteProfileLocal.lean`, `FiniteProfile.lean` |
| Theorem `thm:phase-density` | `thm_phase_density`, `tendsto_downOccurrences_density_sub_phaseProfile`, `tendsto_upOccurrences_density_sub_phaseProfile`, `subseqLimits_downOccurrences_density`, `subseqLimits_upOccurrences_density` | `LayerVolume.lean`, `LayerCounting.lean`, `PhaseDensity.lean` |
| Corollary `cor:density-consequences` | `cor_density_consequences`, `lowerAsymptoticDensity_downOccurrences_eq`, `upperNaturalDensity_downOccurrences_eq`, `exists_hasAsymptoticDensity_downOccurrences_iff`, `pos_lowerAsymptoticDensity_downOccurrences_iff`, `hasLogDensity_downOccurrences`, `hasLogDensity_upOccurrences` | `LogDensity.lean` |
| Corollary `cor:first-density` | `cor_first_density`, `first_order_empty_of_notMem`, `first_order_density_properties`, `four_mul_logDensityValue_one_one`, `four_mul_logDensityValue_one_two`, `four_mul_logDensityValue_one_three`, `four_mul_logDensityValue_one_five` | `FirstDensityIntegral.lean`, `LogDensity.lean` |

## Module Structure

- `Papers/arxiv_2608_19886.lean`: umbrella exporting all 16 leaf modules.
- `Papers/arxiv_2608_19886/Walks.lean`: Fibonacci walks, slow-walk maximal index, golden-ratio identities, fractional phases, and candidate linear system.
- `Papers/arxiv_2608_19886/Canonical.lean`: canonical representations, Chung–Graham–Spiro maximal-index theorem, down/up sets `D` and `U`, gap spectra, and refined occurrence sets.
- `Papers/arxiv_2608_19886/PhaseMap.lean`: uniform linear approximation `L_s → L`, determinant-one equivalence, triangle criterion, phase map `Θ`, and universal phase bounds on `D` and `U`.
- `Papers/arxiv_2608_19886/LayerCoding.lean`: asymptotic layer coding lemma (`lem:layer-coding`).
- `Papers/arxiv_2608_19886/ReturnMap.lean`: finite pattern realization (`lem:finite-realization`) and first-return times of the golden rotation (`lem:return-map`).
- `Papers/arxiv_2608_19886/GapBlocks.lean`: gap-block realization (`lem:gap-blocks`) and lower inclusions `Γ_ℓ ⊆ D_ℓ ∩ U_ℓ` (`ℓ = 1, 2, 3, 4`).
- `Papers/arxiv_2608_19886/ExceptionalConfigs.lean`: exact Fibonacci shift (`lem:exact-shift`), small type tables, occurrence sets of `P₁ .. P₆` (`lem:exceptional-configurations`), and upper bounds on `D₁, U₁, D₂, U₂`.
- `Papers/arxiv_2608_19886/SmallSpectra.lean`: gap restrictions, arithmetic reduction (`lem:arithmetic-reduction`), word obstructions (`lem:word-obstructions`), Theorem `thm:small-spectra`, and disproof of Conjecture `conj:spectrum-symmetry`.
- `Papers/arxiv_2608_19886/PhaseProfile.lean`: rotation intervals `I_h(θ)`, local phase density `g_{ℓ, m}(θ)`, Lipschitz continuity, phase profile `P_{ℓ, m}(λ)`, multiplicative `φ⁴`-periodicity, and cycle-average formula.
- `Papers/arxiv_2608_19886/FiniteProfileLocal.lean`: `ℚ(√5)` algebraicity, breakpoint finiteness, and piecewise affineness of `g_{ℓ, m}` on `[α, β]`.
- `Papers/arxiv_2608_19886/FiniteProfile.lean`: piecewise `A λ + B + C / λ` representation and extremum characterization of `P_{ℓ, m}` (`prop:finite-profile`).
- `Papers/arxiv_2608_19886/LayerVolume.lean`: limit region `Ω_{ℓ, m}`, layer volume `V_{ℓ, m}(s)`, determinant-one change of variables, vertical sections `J(u)`, and the series-to-integral identity.
- `Papers/arxiv_2608_19886/LayerCounting.lean`: line-strip boundary estimates and uniform grid-counting convergence on `S_t` for even and odd layers.
- `Papers/arxiv_2608_19886/PhaseDensity.lean`: scale index `t_*(X)`, phase parameter `λ_X`, tail estimates, odd-layer shift, subsequential limit sets, and Theorem `thm:phase-density`.
- `Papers/arxiv_2608_19886/FirstDensityIntegral.lean`: first-return cell decomposition, exact piecewise formulas for `g_{1, m}` (`m ∈ {1, 2, 3, 5}`), and exact logarithmic-density integrals.
- `Papers/arxiv_2608_19886/LogDensity.lean`: natural/lower/upper/logarithmic density bridges, partial summation, Corollary `cor:density-consequences`, and Corollary `cor:first-density`.

## Building

```bash
lake build
```

## Formalization Notes

Source: Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci walks*,
`arXiv:2608.19886` (`Manuscript.tex`).
