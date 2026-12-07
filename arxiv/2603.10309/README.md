# Refinements of Alon–Babai–Suzuki-Type Intersection Theorems via Non-Shadows and Binomial Support

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiangdong Ai and Mingyu Liu, *Refinements of Alon–Babai–Suzuki-type
intersection theorems via non-shadows and binomial support* (`arXiv:2603.10309`).

## Formalization Notes

Source: Jiangdong Ai, Mingyu Liu, *Refinements of Alon–Babai–Suzuki-type intersection theorems via
non-shadows and binomial support*, `arXiv:2603.10309` (`new.tex`).

None.

## Source & Attribution

- **Title**: *Refinements of Alon-Babai-Suzuki-type intersection theorems via non-shadows and binomial support*
- **Author(s)**: Jiangdong Ai, Mingyu Liu
- **Copyright**: Copyright © 2026 Jiangdong Ai, Mingyu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10309 (`arXiv:2603.10309v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, intermediate claim, theorem, corollary, and sharpness construction in
`new.tex` (`arXiv:2603.10309`) is formalized inside
`namespace Papers.arxiv_2603_10309`. Set-family intersection conditions are stated on the shared
`Set.IsIntersectingOf` and `Set.IsModIntersectingOf` predicates over arbitrary finite ground types
`[Fintype α]`, bounded multilinear spaces reuse `Finset.subsetMonomial` and
`Finset.multilinearSubmodule`, and real binomial expansions reuse `TauCeti.binomialPolynomialBasis`
and `Ring.choose`.

## Source-to-Lean Correspondence

| Source Item (`new.tex`) | Lean Declaration(s) in `Papers.arxiv_2603_10309` |
|:--- |:--- |
| Eq. (1) ($N(n, s, r)$) | `absBound`, `sum_range_add_absBound`, `choose_lt_absBound` |
| Shadows & non-shadows ($\partial_t \mathcal{F}$, $\mathcal{N}_t(\mathcal{F})$) | `levelShadow`, `nonShadow`, `levelShadow_eq_shadow_iterate_of_sized` |
| Theorem 1 (Alon–Babai–Suzuki) | `card_le_absBound` |
| Theorem 2 (Multilevel non-shadow ABS, Eqs. (2)–(3)) | `card_add_sum_nonShadow_le_absBound`, `card_le_sum_levelShadow`, `card_add_sum_nonShadow_le_absBound_iff` |
| Sharpness & near-extremal stability (`new.tex:124-137`, `654-658`) | `sharpness_multilevel_nonShadow`, `sharpness_multilevel_nonShadow_fin5`, `sum_nonShadow_le_of_le_add`, `nonShadow_eq_empty_of_card_eq_absBound` |
| Annihilator & binomial expansion (Eqs. (4), (7)) | `binomPoly`, `annihilatorPoly`, `binomDegreeLTBasis`, `modBinomCoeff`, `modBinomSupport`, `annihilatorPoly_eq_sum_modBinomCoeff` |
| Lemma 3 (ABS Lemma 2.1) & Lemma 4 (Adjoining lemma) | `linearIndependent_subsetMonomial_mul_real`, `linearIndependent_subsetMonomial_mul_adjoin_real` |
| Claims 2.1–2.3 (Triangular, filter, and three-block independence) | `absInterPoly_triangular`, `absFilterPoly_eq_zero_of_mem`, `absFilterPoly_ne_zero_of_card_le`, `linearIndependent_absThreeBlock_real` |
| Theorem 5 (Modular multilevel non-shadow ABS, `new.tex:356-474`) | `card_add_sum_nonShadow_le_absBound_mod`, `card_le_sum_levelShadow_mod`, `exists_modular_nonShadow_witness_fin_five` |
| Theorem 6 & Theorem 7 (Support-sensitive modular bounds) | `card_le_sum_choose_modBinomSupport`, `card_add_sum_nonShadow_le_sum_choose_modBinomSupport`, `card_le_sum_levelShadow_modBinomSupport` |
| Corollary 8 (Almost-initial residue patterns) | `modBinomSupport_almostInitial_subset`, `card_add_sum_nonShadow_le_sum_choose_of_almostInitial`, `card_le_sum_choose_of_almostInitial`, `exists_almostInitial_modular_witness_fin_seven` |
| Corollary 9 (Consecutive residues) | `modBinomSupport_consecutive`, `card_le_choose_of_consecutive`, `powersetCard_attains_consecutive_bound`, `card_lt_absBound_of_consecutive`, `exists_consecutive_modular_witness_fin_five` |
| Section 4 Theorem 10 (Nonmodular binomial-support bound, `new.tex:672-688`) | `realBinomCoeff`, `realBinomSupport`, `card_add_sum_nonShadow_le_sum_choose_realBinomSupport`, `card_le_sum_levelShadow_realBinomSupport`, `card_le_sum_choose_realBinomSupport`, `exists_nonmodular_support_witness_fin_five` |

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2603.10309/Defs.lean` | Alon–Babai–Suzuki upper-level sum `absBound` ($N(n, s, r)$); level $t$-shadows `levelShadow` ($\partial_t \mathcal{F}$) and $t$-non-shadows `nonShadow` ($\mathcal{N}_t(\mathcal{F})$) with uniform bridge to `Finset.shadow`; binomial polynomials `binomPoly`, annihilator polynomials `annihilatorPoly` ($P_L$), truncated binomial basis `binomDegreeLTBasis`, prime-modular coefficients and support (`modBinomCoeff`, `modBinomSupport`), and real coefficients and support (`realBinomCoeff`, `realBinomSupport`). |
| `Papers/arxiv-2603.10309/MultilevelNonShadow.lean` | Subset-monomial multiplication independence (`linearIndependent_subsetMonomial_mul`) and multilevel non-shadow adjoining (`linearIndependent_subsetMonomial_mul_adjoin`); triangular intersection polynomials `absInterPoly`, cardinality-filter polynomials `absFilterPoly`, and three-block linear independence (`linearIndependent_absThreeBlock_real`); the multilevel non-shadow Alon–Babai–Suzuki refinement (`card_add_sum_nonShadow_le_absBound`, `card_le_sum_levelShadow`) and recovery of the classical Alon–Babai–Suzuki bound (`card_le_absBound`); sharpness (`sharpness_multilevel_nonShadow`), near-extremal stability (`sum_nonShadow_le_of_le_add`), extremal top-level coverage (`nonShadow_eq_empty_of_card_eq_absBound`), and the modular non-shadow variant over $\mathbb{F}_p$ (`card_add_sum_nonShadow_le_absBound_mod`, `card_le_sum_levelShadow_mod`). |
| `Papers/arxiv-2603.10309/BinomialSupport.lean` | Layer incidence vectors `levelIncidenceVec`, active direct-sum space `SupportSpace`, and symmetric bilinear pairing `supportPairing` satisfying $B(w_A, w_B) = P_L(\lvert A \cap B \rvert)$; support-sensitive modular bounds (`card_le_sum_choose_modBinomSupport`, `card_add_sum_nonShadow_le_sum_choose_modBinomSupport`, `card_le_sum_levelShadow_modBinomSupport`); falling-factorial span localization (`modBinomSupport_almostInitial_subset`) and almost-initial residue bounds (`card_le_sum_choose_of_almostInitial`, `card_add_sum_nonShadow_le_sum_choose_of_almostInitial`); consecutive-residue collapse (`modBinomSupport_consecutive`, `card_le_choose_of_consecutive`), uniform-layer attainment (`powersetCard_attains_consecutive_bound`), and strict non-attainability of $N(n, s, r)$ for $2 \le r \le s \le n$ (`card_lt_absBound_of_consecutive`); and the nonmodular binomial-support theorem over $\mathbb{R}$ (`card_add_sum_nonShadow_le_sum_choose_realBinomSupport`, `card_le_sum_levelShadow_realBinomSupport`, `card_le_sum_choose_realBinomSupport`). |
| `Papers/arxiv-2603.10309/Witnesses.lean` | Concrete finite witnesses verifying joint-hypothesis non-vacuity and strict non-shadow deficits for the modular multilevel non-shadow theorem (`exists_modular_nonShadow_witness_fin_five`) and almost-initial residue collapse (`exists_almostInitial_modular_witness_fin_seven`). |
| `Papers/arxiv-2603.10309.lean` | Top-level entry module re-exporting all modules of the formalization. |
