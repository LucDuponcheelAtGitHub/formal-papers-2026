# Spectral Gap for the Binary Fixed-Margin Swap Chain (`arXiv:2606.22636`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Weibo Fu, Qian Qin, and Guanyang Wang,
*Spectral Gap for the Binary Fixed-Margin Swap Chain* (`arXiv:2606.22636`).

## Source & Attribution

- **Title**: *Spectral Gap for the Binary Fixed-Margin Swap Chain*
- **Author(s)**: Weibo Fu, Qian Qin, Guanyang Wang
- **Copyright**: Copyright © 2026 Weibo Fu, Qian Qin, Guanyang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22636 (`arXiv:2606.22636`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- Every compiled definition, lemma, proposition, theorem, corollary, and remark in
  `main.tex` (`arXiv:2606.22636v2`) is formalized faithfully inside
  `namespace Papers.arxiv_2606_22636`.
- Mixing-time upper bounds in Theorem 2.2 (`mixingTime_lazySwapMatrix_le`,
  `mixingTime_lazySwapMatrix_le_two_pow`, `theorem_main`) are stated for all `0 < ε ≤ 1`,
  matching the standard domain of total-variation mixing times (for `ε > |Ω(r, c)|` the
  logarithm `log |Ω(r, c)| + log ε⁻¹` is negative whereas `t_mix(ε) = 0`).

## Module Map & Paper Correspondence

| Module | Paper Section / Result | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | §§2–3 | `FixedMarginSpace`, `swapMove`, `nonLazySwapMatrix`, `lazySwapMatrix`, `rowPairProj`, `heatBathMatrix` |
| `PathCoupling.lean` | §§3, 5.2 | `lipschitz_contraction_of_natPathCoupling`, `one_sub_le_spectralGap_of_natPathCoupling` |
| `Connectivity.lean` | Prop. 2.1 (`prop:connectivity`), Remark 2.3 | `swapReachable_all`, `isPrimitive_lazySwapMatrix`, `isPrimitive_heatBathMatrix`, `spectralGap_lazySwapMatrix_sharp` |
| `HeatBathComparison.lean` | Lemma 3.1 (`lem:two-column`) | `condSwapMatrix_dirichletEnergy_ge`, `dirichletEnergy_lazySwapMatrix_ge_heatBath`, `spectralGap_lazySwapMatrix_ge_heatBath` |
| `ThreeRowReduction.lean` | Lemma 4.1 (`lem:three-row-reduction`), §6 (`m = 2`) | `rowPairProj_comm_of_disjoint`, `spectralGap_heatBathMatrix_of_threeRow`, `spectralGap_heatBathMatrix_two_rows` |
| `JohnsonHarmonics.lean` | Lemmas 5.5–5.6 (`lem:johnson-decomp`, `lem:disjoint-average`) | `johnsonHarmonic`, `harmonicLift`, `johnson_harmonic_decomp`, `exists_harmonic_decomp`, `disjoint_average_harmonicLift` |
| `CountSector.lean` | Lemmas 5.2–5.3 (`lem:sandwich`, `lem:bessel`) | `sandwich_coupling`, `besselChain_spectralGap_ge`, `besselChain_l2Inner_le` |
| `QuotientIntertwining.lean` | Lemma 5.9 (`lem:quotient`) | `quotient_intertwining_eigenvalue_le`, `spectralRadius_le_one_of_rowSum_le_one`, `descFactorial_mul_add_le` |
| `ThreeRowModel.lean` | §§5.1–5.2, Lemma 5.4 (`lem:count-id`) | `ThreeRowState`, `threeRowProj`, `threeRowKernel`, `fixedMarginThreeRowEquiv`, `threeRowKernel_l2Inner_le_of_countDependent` |
| `ThreeRowSectors.lean` | §5.3, Eq. (`eq:projection-formula`), Lemma 5.7 (`lem:sector-decomp`) | `ActiveIndex`, `sectorGen`, `rowCountSubspace`, `harmonicSector`, `sectorCoeffMatrix`, `threeRowProj_sectorGen`, `totalRowSubspace_eq_iSup_harmonicSector`, `harmonicSector_orthogonal`, `iSupIndep_harmonicSector`, `harmonicSector_invariant`, `harmonicSector_zero_zero_eq` |
| `ThreeRowSpectrum.lean` | Lemma 5.8 (`lem:row-substochastic`), Prop. 5.10 (`prop:nonscalar`), Thm. 5.1 (`thm:three-row`) | `sectorCoeffMatrix_rowSum_le_one`, `sectorCoeffMatrix_spectralRadius_le_one`, `threeRowKernel_eigenvalue_le_two_thirds_on_harmonicSector`, `spectralGap_threeRowKernel_ge`, `sum_l2Var_threeRowProj_le_two_mul_l2Var`, `spectralGap_heatBathMatrix_three_rows` |
| `Main.lean` | §1 (Curveball), Thm. 2.2 (`thm:main`), §6 | `spectralGap_heatBathMatrix_ge`, `mixingTime_heatBathMatrix_le`, `spectralGap_lazySwapMatrix_ge`, `mixingTime_lazySwapMatrix_le`, `mixingTime_lazySwapMatrix_le_two_pow`, `theorem_main`, `nonvacuity_perm3` |
| `MihailVazirani.lean` | §2 (edge expansion), Cor. 2.4 (`cor:MV-fixed-margin`) | `edgeBoundary`, `HasEdgeExpansionAtLeastOne`, `swapGraph`, `fixedMarginPolytope`, `polytopeGraph`, `cor_MV_fixed_margin`, `nonvacuity_mv_perm3` |

## Formalization Notes

None.

## Related formalizations

- [https://github.com/guanyangwang/ktv-swap-lean-comparator](https://github.com/guanyangwang/ktv-swap-lean-comparator) — Independent Lean 4 formalization (KTV Swap Chain Comparator) of arXiv:2606.22636.
