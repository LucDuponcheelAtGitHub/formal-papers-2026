# Sarymsakov-Type Semigroups With Support Dominance and Nested Mixing Cores

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.05050v1`.

## Source & Attribution

- **Title**: *Sarymsakov-Type Semigroups With Support Dominance and Nested Mixing Cores*
- **Author(s)**: Shun-Pin Hsu
- **Copyright**: Copyright © 2026 Shun-Pin Hsu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05050 (`arXiv:2609.05050v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, examples, remarks, and Table I class relations in
the compiled source (`paper_A_sarymsakov_TAC_almost_semigroup_emphasis.tex`, `arXiv:2609.05050v1`)
are formalized in `namespace Papers.arxiv_2609_05050` and proved unconditionally under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

Every result is stated on canonical shared matrix carriers: `Matrix.rowStochastic` (Mathlib),
`Matrix.spanSeminorm` and `Matrix.dobrushinCoeff` (`PaperLib.LinearAlgebra.Matrix.DobrushinSpan`),
and `Matrix.constColMatrix` and `Matrix.consensusInfSeminorm`
(`PaperLib.LinearAlgebra.Matrix.ConsensusSeminorm`).

One minor typographic discrepancy in Remark 7 (`paper_A_sarymsakov_TAC_almost_semigroup_emphasis.tex:704`)
is documented and formally resolved in [Formalization Notes](#formalization-notes) (the equality
$\mathcal{E}(R) = \mathcal{U}(R)$ fails for $R$ of Example 1, Equation (18), whereas
$\mathcal{T}_0 \subsetneq \mathcal{E}(R) \subsetneq \mathcal{U}(R) \subsetneq
\mathcal{T}_{\mathrm{AS}}$ and $\mathcal{T}_0 \subsetneq \mathcal{E}(\tilde{R}) =
\mathcal{U}(\tilde{R}) \subsetneq \mathcal{T}_{\mathrm{AS}}$ both hold).

## Module Map

| Module | Paper Sections & Content |
| --- | --- |
| `Papers.arxiv_2609_05050.Defs` | Core definitions for Sections II–V ($\mathrm{supp}$, $F_A$, $\succeq$, `GE`/`GR`, scrambling, $\mathcal{T}_0$, SIA, consensus sets, $h_{\mathrm{scr}}$, $\theta_{\mathcal{P}, h}$, $\uparrow A$, $K(R)$, $\mathcal{E}(R)$, $\mathcal{U}(R)$, $\mathcal{T}_{\mathrm{B}}(r)$, $h_{n,r}$, $\mathcal{T}_{\mathrm{NE}}(r)$, $\mathrm{lev}_{\mathrm{NE}}$, $\mathcal{T}_{\mathrm{AS}}(r)$, $\mathrm{lev}_{\mathrm{AS}}$, $\mathcal{T}_{\mathrm{AS}}^{[m]}$, $L_n$). |
| `Papers.arxiv_2609_05050.Preliminaries` | Section II: Lemma 1 (`lem_dobrushin`), SIA power-scrambling equivalence (`isSIA_iff_exists_pow_isScrambling`), Lemma 2 (`lem_support_part1`, `lem_support_part2`, `lem_support_part3`), Remark 1 (`rowNormalizeMatrix_mem_rowStochastic_and_support`), Lemma 3 (`lem_normalized`), classical Sarymsakov horizon (`prodSet_sarymsakovClass_subset_scrambling`), Lemma 4 (`lem_compact`), and block-product identities. |
| `Papers.arxiv_2609_05050.SupportUpperHull` | Section III: finiteness and initial-segment structure of $K(R)$, Theorem 1 (`thm_upper`), Example 1 (`equalPatternClass_ssubset_powerSupportUpperHull_exUpperR`), and Remark 2 (`eq_zero_of_mem_rowStochastic_add_isNonneg`). |
| `Papers.arxiv_2609_05050.FixedCoreBlock` | Section IV: Lemma 5 (`lem_TBsia`) and terminal-class uniqueness, Theorem 2 (`thm_TBclosure`), Theorem 3 (`thm_TBhorizon`, sharpness via $C_q$ and $P_{n,r}$), Example 2 (`switchedFamily_disagreement_bound`), and Example 3 (`exRowAllowable_mul_terminalClasses_and_not_isSIA`). |
| `Papers.arxiv_2609_05050.AlmostSarymsakov` | Section V: Proposition 1 (`prop_TNEcompatibility`), Remark 4 (`one_mem_nestedExpansionClassAt_one`), Proposition 2 (`prop_TAScompatibility`), Theorem 4 (`thm_TASsemigroup` with $A_n$ witness), Theorem 5 (`thm_universal`, $L_n = (n-1)(n-1)!$), and compact-family contraction rate (`compact_contraction_almostSarymsakovClass`). |
| `Papers.arxiv_2609_05050.ClassRelations` | Section V Remarks 5–7 & Example 4 (`scramblingHorizon_almostSarymsakovClass_three`, `ex_higherGE_union_fixedCoreBlockClass_not_semigroup`, `isMatrixSemigroup_conjugateAlmostSarymsakovClass`, `rem_commonOrdering_counterexample`, `rem_cxpm_of_mem_sarymsakovClass`, `rem_cxpm_nonmaximality`) and Section VI Table I class relations (`fixedCoreBlockClass_one_ssubset_sarymsakovClass`, `fixedCoreBlockClass_incomparable_sarymsakovClass`, `sarymsakovClass_ssubset_nestedExpansionClass`). |
| `Papers.arxiv_2609_05050` | Umbrella module re-exporting all six modules. |

## Verification

Build and check the full paper target with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_05050
```

## Formalization Notes

Source version: `arXiv:2609.05050v1` (`paper_A_sarymsakov_TAC_almost_semigroup_emphasis.tex`),
Shun-Pin Hsu, *Sarymsakov-Type Semigroups With Support Dominance and Nested Mixing Cores*.

### Discrepancies Identified

1. **Remark 7 (`paper_A_sarymsakov_TAC_almost_semigroup_emphasis.tex:704`) —
   Equal-pattern vs. support upper hull relation for $R$ vs. $\tilde{R}$**:
   - **Compiled source claim**: Line 704 states: *"Comparing $R$ and $\tilde{R}$ suggests
     $\mathcal{T}_0 \subsetneq \mathcal{E}(R) = \mathcal{U}(R) \subsetneq
     \mathcal{T}_{\mathrm{AS}}$."*
   - **Mathematical issue**: For the matrix $R$ defined in Example 1 (Equation (18), Section III),
     Example 1 already establishes $P \in \mathcal{U}(R) \setminus \mathcal{E}(R)$, so
     $\mathcal{E}(R) \neq \mathcal{U}(R)$ and the strict inclusion
     $\mathcal{E}(R) \subsetneq \mathcal{U}(R)$ holds instead. By contrast, for the companion
     matrix $\tilde{R}$ defined in Remark 7 (Section V), every stochastic matrix strictly
     support-dominating $\tilde{R}$ is already in $\mathcal{T}_0$, so
     $\mathcal{T}_0 \subsetneq \mathcal{E}(\tilde{R}) = \mathcal{U}(\tilde{R}) \subsetneq
     \mathcal{T}_{\mathrm{AS}}$ holds.
   - **Formalization**: Both the counterexample to the literal equality $\mathcal{E}(R) =
     \mathcal{U}(R)$ (`Papers.arxiv_2609_05050.rem_cxpm_nonmaximality` and
     `Papers.arxiv_2609_05050.equalPatternClass_ssubset_powerSupportUpperHull_exUpperR`), the
     repaired chain $\mathcal{T}_0 \subsetneq \mathcal{E}(R) \subsetneq \mathcal{U}(R)
     \subsetneq \mathcal{T}_{\mathrm{AS}}$, and the exact chain $\mathcal{T}_0 \subsetneq
     \mathcal{E}(\tilde{R}) = \mathcal{U}(\tilde{R}) \subsetneq \mathcal{T}_{\mathrm{AS}}$
     (`Papers.arxiv_2609_05050.equalPatternClass_eq_powerSupportUpperHull_remCxpmRtilde`) are
     proved under standard Lean axioms in `Papers/arxiv_2609_05050/ClassRelations.lean`. The
     intended conclusion of Remark 7—that $\mathcal{U}(R)$ is not the largest SIA semigroup
     containing $\mathcal{E}(R)$—holds unaffected.
