# Riccati Stability Without Auxiliary Matrices (`arXiv:2609.06275v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeffrey Humpherys, *Riccati Stability Without Auxiliary Matrices*
(`arXiv:2609.06275v2`, `Riccati_final.tex`).

## Source & Attribution

- **Title**: *Riccati Stability Without Auxiliary Matrices*
- **Author(s)**: Jeffrey Humpherys
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.06275 (`arXiv:2609.06275v2`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, example, and remark in Sections
1–5 of `Riccati_final.tex` (`arXiv:2609.06275v2`) is formalized and
verified without `sorry`, strictly **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

In Section 4 (`Example 4.1`), the manuscript states decimal approximations (`≈ 0.272`, `≈ 0.45278`,
`≈ 0.502`, `≈ 0.679`, `≈ 1.13`, and maximizing frequency near `|ω| = 2.8754`). In Lean, the exact
algebraic identity `\eqref{eq:example_exact}` (`example_ellipsoidalNorm_sq_eq_spectralRadius`) and
exact variational evaluation `example_riccatiCovRadius_eq_sSup_pair_word` are proved alongside
certified rational bounds (`7 / 20`, `2 / 5`, `12 / 25`, `7 / 8`) establishing the strict
separation `sup_ω r(G_{A,B}(ω)) < ρ_R(A, B) < sup_ω ‖G_{A,B}(ω)‖₂` (`example_strict_sandwich`),
Riccati stability of `(A, B)` (`example_isRiccatiStable`), and strong delay-independent stability
without Riccati stability for `(A, (5/2) • B)` (`example_scaled_strong_not_riccatiStable`).

## Module Map

- `Papers/arxiv_2609_06275.lean`: root umbrella module re-exporting all eleven paper submodules.
- `Papers/arxiv_2609_06275/RankOneCovariance.lean`: rank-one outer products `rankOneCov`,
  congruence/trace pairings, and eigenvector covariance amplification at `(spectralRadius ℂ X).toReal`.
- `Papers/arxiv_2609_06275/CovarianceRadius.lean`: Section 2 `covBalanceSet`, `covRadius`
  (`def:cov`, `eq:covdef`), trace bound `le_sSup_norm_sq_of_mem_covBalanceSet`, scaling/similarity
  invariance, and compactness attainment `isGreatest_covBalanceSet`.
- `Papers/arxiv_2609_06275/EllipsoidalDuality.lean`: `ellipsoidalConj`, Loewner-order norm
  duality `norm_ellipsoidalConj_le_iff_of_posDef`, Hahn–Banach + Carathéodory duality
  `covRadius_eq_sInf_sSup_ellipsoidalNorm` (`thm:covdual`), and single-matrix reduction
  `covRadius_pair_zero_eq_spectralRadius` (`rem:single`).
- `Papers/arxiv_2609_06275/WordSpectralBounds.lean`: suffix-product chains `wordChainVec`,
  telescoping covariance identity `sum_mul_rankOneCov_conjTranspose_wordChainVec`, word spectral
  bounds `spectralRadius_prod_rpow_le_covRadius` (`lem:word`), and a nilpotent `Fin 2` witness
  with pointwise spectral radius `0` and covariance radius `1`.
- `Papers/arxiv_2609_06275/DelayStability.lean`: Section 1 delay system `IsDelaySol` (`eq:delay`),
  Lyapunov–Krasovskii functional `lyapunovKrasovskii` (`eq:lk`), block LMI `riccatiLMI` (`eq:lmi`),
  derivative identities along solutions, and delay-independent asymptotic convergence
  `tendsto_zero_of_riccatiLMI_neg`.
- `Papers/arxiv_2609_06275/RiccatiStability.lean`: `riccatiOp`, Schur complement equivalence
  `riccatiLMI_neg_iff_riccatiOp_neg`, `IsRiccatiStable` (`eq:ric`), `B = 0` reduction
  `isRiccatiStable_zero_right_iff`, resolvent family `resolventFamily` (`eq:G`), joint-scaling
  quotient identity `resolventFamily_joint_smul_div` (Remark 3.4), symmetries, cocompact decay, and
  Lemma 1.1 (`lem:brl`, `eq:metric`).
- `Papers/arxiv_2609_06275/MainCharacterization.lean`: Section 3 `resolventCompactSet`,
  `riccatiCovRadius` (`eq:rhoR`), real symmetrization and Theorem 3.1
  `isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one` (`thm:main`, `eq:main`),
  finite obstruction certificate (`cor:finitecert`), frequency-domain bounds
  `riccatiCovRadius_sandwich` and `spectralRadius_prod_rpow_resolventFamily_le_riccatiCovRadius`
  (`prop:bounds`, `eq:sandwich`, `eq:resolventword`), and Remark 3.4 invariances.
- `Papers/arxiv_2609_06275/TwoDimExampleExact.lean`: Section 4 Example 4.1 (`ex:2d`) matrices,
  Hurwitz stability and spectrum `-2 ± 2√2 i`, explicit resolvent formula, intertwining identity,
  exact identity `example_ellipsoidalNorm_sq_eq_spectralRadius` (`eq:example_exact`), and exact
  evaluation `example_riccatiCovRadius_eq_sSup_pair_word`.
- `Papers/arxiv_2609_06275/TwoDimExampleBounds.lean`: certified rational bounds and strict
  sandwich `example_strict_sandwich`, Riccati stability `example_isRiccatiStable`, and `c = 5 / 2`
  scaled counterexample `example_scaled_strong_not_riccatiStable`.
- `Papers/arxiv_2609_06275/ContinuousMapOperatorNorm.lean`: faithful `ℓ²` multiplication
  representation and matrix-norm formula `continuousMap_matrixNorm_eq` on `C(α, ℂ)`.
- `Papers/arxiv_2609_06275/OperatorSpaceRadius.lean`: Section 5 bisection equivalence
  `riccatiCovRadius_lt_iff_isRiccatiStable_smul_inv` and LMI form, entry-span operator space
  `resolventEntrySpace`, `opSpaceSimilarityRadius`, and equality with the Shalit–Shamovich
  similarity radius `opSpaceSimilarityRadius_resolventEntryMatrix_eq_riccatiCovRadius`.

## Verification

Build, lint, module-system compliance, and axiom checks under `Lean v4.36.0`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_06275'
lake exe axioms --module 'Papers.arxiv_2609_06275'
```

## Formalization Notes

Compiled manuscript inspected: `Riccati_final.tex` (Jeffrey
Humpherys, *Riccati Stability Without Auxiliary Matrices*, `arXiv:2609.06275v2`, 436 compiled
lines ending at `\end{document}`).

## Related formalizations

- **jhumpherys/papers riccati-stability/lean (Lean 4 formalization by Jeffrey Humpherys)** ([https://github.com/jhumpherys/papers/tree/main/riccati-stability/lean](https://github.com/jhumpherys/papers/tree/main/riccati-stability/lean)) — Author's original Lean 4/Mathlib formalization of Sections 2-4 of 'Riccati Stability Without Auxiliary Matrices' accompanying arXiv:2609.06275 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
- **Lean formalization of Riccati Stability Without Auxiliary Matrices (Zenodo archive by Jeffrey Humpherys)** ([https://zenodo.org/records/23287150](https://zenodo.org/records/23287150)) — Author's archived Lean 4/Mathlib formalization (doi:10.5281/zenodo.23287150) accompanying arXiv:2609.06275 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
