# Formalization of `arXiv:2609.13476`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Koyar Afrasyab, *"Edge-addition monotonicity of positive $p$-energy fails for every $p \ge 1$"* (`arXiv:2609.13476`, submitted 2026-09-11).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Edge-addition monotonicity of positive p-energy fails for every p >= 1*
- **Author(s)**: Koyar Afrasyab
- **Copyright**: Copyright © 2026 Koyar Afrasyab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13476 (`arXiv:2609.13476v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, and corollary in `main.tex` is formalized in full inside `namespace Papers.arxiv_2609_13476` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

For Corollary 1 (`cor:allp`, covering all real `p ≥ 1`), the paper cites Tang–Liu–Wang (2026) on `1 ≤ p < 3` and invokes Theorem 1 on `p ≥ 3`. Rather than introducing an external axiom for `1 ≤ p ≤ 2`, `LowExponentPair.lean` directly constructs and proves strict energy decrease for the explicit `10`-vertex chain pair $H_{4,4,2}^{(0)}$ and $H_{4,4,2}^{(1)}$ across `[1, 2]` via the generalized Descartes rule (`lem:descartes`), yielding a completely unconditional proof of Corollary 1 under standard Lean axioms.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_13476.lean` | Root export module | Imports all 10 formalization modules |
| `ChainConstruction.lean` | §§1–2 (`eq:Bt`, orthogonal cancellation) | `posEnergy`, `negEnergy`, `generalChainGraphZero`, `chainGraphZero`, `chainQuotientMatrix`, `posEnergy_generalChainGraphOne_sub_generalChainGraphZero`, `charpoly_adjMatrix_chainGraphZero_self` |
| `PathSpectralSigns.lean` | §§2–4 ($Q_+^s$, noninteger & integer endpoint signs) | `posSpectralPower`, `pathSineBasis`, `limitQuotient`, `posSpectralPower_limitQuotient_end_neg_of_not_int`, `posSpectralPower_limitQuotient_end_neg_of_int` |
| `QuotientPerturbation.lean` | §2 (`eq:uniform-matrix-pert`, `eq:uniform-large-eigs`) | `scaledQuotientMatrix`, `limitPaddedMatrix`, `tendsto_uniform_eigenvalues₀_scaledQuotientMatrix` |
| `StrayEigenvalues.lean` | §2 (`eq:small-core-bound`, `eq:stray-O1`) | `mulVec_scaledQuotientMatrix_components`, `tendsto_stray_mode_energy_zero` |
| `PositiveModeAsymptotics.lean` | §2 (`eq:endpoint-small`–`eq:uniform-xz`) | `spectralGap`, `pos_mode_uniform_asymp` |
| `QuotientLimit.lean` | §2 (Hellmann–Feynman, Lemma 1 `lem:limit` / `eq:limit`) | `hasDerivAt_eigenvalues₀_chainQuotientMatrix`, `tendsto_posEnergy_generalChainGraph_sub`, `tendsto_posEnergy_chainGraph_sub` |
| `RationalCertificate.lean` | §5 (`38`-vertex $p=4$ certificate $J_0, J_1$) | `pFourCertGraphZero`, `pFourCertGraphOne`, `charpoly_pFourCertGraphZero`, `trace_adjMatrix_pFourCert_pow_four_sub`, `posEnergy_pFourCert_sub_lt` |
| `FailureInterval.lean` | §6 (Lemma 2 `lem:descartes`, $17$-vertex pair, Theorem 2 `thm:fullinterval`) | `card_zeros_rpow_sum_le_signVariations`, `seventeenGraphZero`, `seventeenGraphOne`, `posEnergy_seventeenGraphOne_lt_iff`, `existsUnique_seventeenGraph_failure_interval` |
| `LowExponentPair.lean` | Corollary 1 support on `[1, 2]` ($H_{4,4,2}$) | `tenGraphZero`, `tenGraphOne`, `posEnergy_tenGraphOne_lt_of_one_le_le_two` |
| `AllExponents.lean` | §1 (`thm:main`, `cor:allp`), §§3–4 | `exists_chainGraph_counterexample_of_two_lt`, `exists_infinite_counterexample_of_two_lt`, `infinite_card_counterexample_of_two_lt`, `exists_counterexample_of_one_le`, `not_monotone_posEnergy_of_one_le` |
