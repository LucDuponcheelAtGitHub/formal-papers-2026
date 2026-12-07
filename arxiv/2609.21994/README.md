# Minimum Distances of Primitive Narrow-Sense BCH Codes via Good Zero-Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimum distances of primitive narrow-sense BCH codes via good zero-sets*
- **Author(s)**: Run Zheng
- **Copyright**: Copyright © 2026 Run Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21994 (`arXiv:2609.21994v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, and corollaries (Definition 1, Lemmas 1–5, Theorems 1–9, and Corollaries 1–4) of Run Zheng, *"Minimum distances of primitive narrow-sense BCH codes via good zero-sets"* (`arXiv:2609.21994v2`), isolated inside `namespace Papers.arxiv_2609_21994`.

- **Axioms**: Proven strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional conjectures. In particular, Lemma 5 ($d(\mathcal{C}_{(q, m, q^t + 1)}) = q^t + 1$ for $0 < t \mid m$, $t < m$) and the dimension formula $(q - k)^m - 1$ in Corollary 4 are proved in full from finite-field trace, norm, and cyclotomic coset theory.
- **Note on tables**: Numerical example tables (Tables I–IV, computed with Magma in the preprint) are descriptive illustrations rather than theorems and are not tabulated separately.

## Module Structure & Source Correspondence

| Source (`arXiv:2609.21994v2`) | Mathematical Content | Lean 4 Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section I, Definition 1 | $\mathbb{F}_q$-good and strict $\mathbb{F}_q$-good zero-sets | `IsGoodZeroSet`, `IsStrictGoodZeroSet` | [Defs.lean](Papers/arxiv_2609_21994/Defs.lean) |
| Section III & Appendix, Lemma 1 | Euler--Jacobi vanishing identity | `eulerJacobi_vanishing` | [Defs.lean](Papers/arxiv_2609_21994/Defs.lean) |
| Section III, Theorem 1 | Minimum-distance criterion $d(\mathcal{C}_{(q,m,\delta)}) = \delta$ | `hammingMinDist_bchCode_eq_iff_exists_isGoodZeroSet` | [Defs.lean](Papers/arxiv_2609_21994/Defs.lean) |
| Section IV.1 & Appendix, Lemma 2 | Artin--Schreier splitting when $\mathrm{Tr}_{\mathbb{F}/\mathbb{F}_p}(\alpha) = 0$ | `splits_X_pow_sub_X_sub_C` | [LinearizedConstruction.lean](Papers/arxiv_2609_21994/LinearizedConstruction.lean) |
| Section IV.1, Theorem 2 | Single-step $p$-linearized polynomial substitution | `exists_isGoodZeroSet_pLinearizedPreimage` | [LinearizedConstruction.lean](Papers/arxiv_2609_21994/LinearizedConstruction.lean) |
| Section IV.1, Corollary 1 | Iterated $p$-linearized preimage enlargement | `exists_isGoodZeroSet_pLinearized_iterate` | [LinearizedConstruction.lean](Papers/arxiv_2609_21994/LinearizedConstruction.lean) |
| Section IV.2 & Appendix, Lemma 3 | Kummer root-fiber decomposition in $\mathbb{F}_{q^h} / \mathbb{F}_{q^s}$ | `card_roots_X_pow_sub_C_and_disjoint` | [Constructions.lean](Papers/arxiv_2609_21994/Constructions.lean) |
| Section IV.2, Theorem 3 | $v$-th-power preimage construction | `isGoodZeroSet_pow_preimage` | [Constructions.lean](Papers/arxiv_2609_21994/Constructions.lean) |
| Section IV.3, Theorem 4 | Shifted inverse construction | `isGoodZeroSet_shiftedInv` | [Constructions.lean](Papers/arxiv_2609_21994/Constructions.lean) |
| Section IV.4, Theorem 5 | Special polynomial construction $U(x) = \beta + x^r H(x)^p$ | `isGoodZeroSet_specialPoly` | [Constructions.lean](Papers/arxiv_2609_21994/Constructions.lean) |
| Section V.1 & Appendix, Lemma 4 | Strict $\mathbb{F}_q$-good zero-sets of size $t$ and span $\le \lceil\log_p t\rceil$ | `exists_isStrictGoodZeroSet_finrank_le_clog` | [SubfieldFamilies.lean](Papers/arxiv_2609_21994/SubfieldFamilies.lean) |
| Section V.1, Theorem 6 | Family $\delta = (1 + v(t p^u - 1))p^b - 1$ | `hammingMinDist_bchCode_eq_of_plinearized_pow` | [SubfieldFamilies.lean](Papers/arxiv_2609_21994/SubfieldFamilies.lean) |
| Section V.1, Corollary 2 | Four specializations of Theorem 6 | `hammingMinDist_bchCode_eq_of_special_form` | [SubfieldFamilies.lean](Papers/arxiv_2609_21994/SubfieldFamilies.lean) |
| Section V.2, Lemma 5 | Subfield designed distance $d(\mathcal{C}_{(q,m,q^t+1)}) = q^t + 1$ | `hammingMinDist_bchCode_eq_pow_add_one` | [SubfieldFamilies.lean](Papers/arxiv_2609_21994/SubfieldFamilies.lean) |
| Section V.2, Theorem 7 | Family $\delta = (1 + v((q^t + 2)p^u - 1))p^b - 1$ | `hammingMinDist_bchCode_eq_of_pow_add_two_plinearized` | [Families.lean](Papers/arxiv_2609_21994/Families.lean) |
| Section V.2, Corollary 3 | Three specializations of Theorem 7 | `hammingMinDist_bchCode_eq_of_pow_add_two_cases` | [Families.lean](Papers/arxiv_2609_21994/Families.lean) |
| Section V.3, Theorem 8 | Family $\delta = k \frac{p^a - 1}{p^g - 1} + 1$ ($g = \gcd(a, e)$) | `hammingMinDist_bchCode_eq_k_mul_sub_div_add_one` | [Families.lean](Papers/arxiv_2609_21994/Families.lean) |
| Section V.3, Corollary 4 | Distance and dimension $(q - k)^m - 1$ for $a = em$ | `hammingMinDist_and_finrank_bchCode_eq_k_mul_sub_div_add_one` | [Families.lean](Papers/arxiv_2609_21994/Families.lean) |
| Section V.4, Theorem 9 | Sporadic distances $q^{2r} + 1$ ($5r \mid m$) and $q^{3r} + 1$ ($8r \mid m$) | `hammingMinDist_bchCode_eq_pow_two_and_three_mul_add_one` | [SporadicFamilies.lean](Papers/arxiv_2609_21994/SporadicFamilies.lean) |

## Building & Verifying

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2609_21994'
```
