# Improvement on the Erdős–Kleitman Conjecture via the KKL Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gennian Ge, Jialuo Wang, and Zixiang Xu, *"Improvement on the Erdős-Kleitman conjecture via the KKL theorem"* (`arXiv:2603.18948v1`).

## Source & Attribution

- **Title**: *Improvement on the Erdős-Kleitman conjecture via the KKL theorem*
- **Author(s)**: Gennian Ge, Jialuo Wang, Zixiang Xu
- **Copyright**: Copyright © 2026 Gennian Ge, Jialuo Wang, Zixiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18948 (`arXiv:2603.18948v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **KKL constant:** In Theorem 2.5 (`kkl_bool_setFamily_bound`, `exists_coordInf_setFamily_ge_kkl`, `kkl_bool_function_bound`), Lemma 2.6 (`exists_coord_boundary_ge_kkl`, `exists_coord_boundary_eq_one_ge_kkl`), and Theorem 1.2 (`card_ge_via_kkl`), the formalization proves and uses the exact constant $\frac{1}{2\sqrt{5}}$ from the paper (established in `PaperLib.Analysis.BooleanFunction.InfluenceSq`), while also exposing the parametric form `card_ge_via_kkl_of_section_const` for any constant $c \ge 0$.
- **Range of $s$:** Theorem 1.1 (`card_ge_blst_2018`) holds sharply for $2 \le s \le 2^n$ (with converse `not_card_ge_blst_2018_of_two_pow_lt` for $s > 2^n$), while Proposition 2.4 (`IsMatchingSaturated.compls_compl_eq`) and Theorems 1.2–1.3 (`card_ge_via_kkl`, `card_ge_algebraic_threshold`) hold for $2 \le s \le n + 1$ (see `## Formalization Notes` below). Claims 3.1–3.2 (`iterDisjointOcc_sectionOut_subset_compls`, `card_iterDisjointOcc_diversity_bound`) and Corollary 4.1 hold for all $s \ge 2$ without an upper bound on $s$.

## Formalization Notes

- **Empty-set / $s$-tuple matching convention (`Improved_bound_on_s-saturated_families.tex:138-140`, `arXiv:2603.18948v1`):**
  The paper defines $\mathcal{F} \subseteq 2^{[n]}$ to be $s$-saturated if it contains no $s$ pairwise disjoint sets and no set can be added while preserving this property. `Papers.arxiv_2603_18948.IsMatchingSaturated` directly formalizes this condition via $s$-tuples $(A_1, \dots, A_s) \in \mathcal{F}^s$ of pairwise disjoint sets (`Fin s → Finset α`), without an explicit $\emptyset \notin \mathcal{F}$ hypothesis in the definition; `Papers.arxiv_2603_18948.IsMatchingSaturated.empty_notMem` derives $\emptyset \notin \mathcal{F}$ directly (since $(\emptyset, \dots, \emptyset)$ is pairwise disjoint), and `Papers.arxiv_2603_18948.isMatchingSaturated_iff` proves equivalence with $\emptyset \notin \mathcal{F}$ together with the distinct-set matching number condition `Finset.setMatchingNum ℱ < s` and maximality over nonempty sets. By contrast, under the distinct-set matching formulation `Finset.IsSetMatching` (which counts distinct sets in a `Finset (Finset α)`) without excluding $\emptyset$, allowing $\emptyset \in \mathcal{F}$ breaks Proposition 2.3 (`IsUpperSet`), Proposition 2.4 ($\overline{\mathcal{F}^c} = \mathcal{F}^{\Box (s-1)}$), and Theorems 1.1–1.3 even within $2 \le s \le n + 1$: at $n = 3, s = 3$, $\mathcal{F} = \{\emptyset\} \cup \{A \subseteq \mathrm{Fin}\,3 : 0 \in A\}$ satisfies $\nu(\mathcal{F}) = 2 < 3$ and maximality while $|\mathcal{F}| = 5 < \frac{16}{3} = (1 - \frac{1}{3}) \cdot 2^3$ (formalized under standard Lean axioms in `Papers.arxiv_2603_18948.counterexample_empty_allowed_fin_three`).
- **Boundary regime $s \le n + 1$ in Proposition 2.4 and Theorems 1.1–1.3 (`Improved_bound_on_s-saturated_families.tex:143-172` and `Improved_bound_on_s-saturated_families.tex:224-228`, `arXiv:2603.18948v1`):**
  The statements of Proposition 2.4 and Theorems 1.1–1.3 state $s \ge 2$ without repeating the upper bound $s \le n + 1$ that appears explicitly in the definition of $g(n, s)$ (`Improved_bound_on_s-saturated_families.tex:162`) and at the start of Section 4 (`Improved_bound_on_s-saturated_families.tex:610`). Under the standard convention $\mathcal{F} \subseteq 2^{[n]} \setminus \{\emptyset\}$, whenever $s \ge n + 2$, every matching of nonempty subsets of $[n]$ has size at most $n \le s - 2$, so $\mathcal{F} = 2^{[n]} \setminus \{\emptyset\}$ is $s$-saturated while $\mathcal{F}^{\Box (s - 1)} = \emptyset \ne \{[n]\} = \overline{\mathcal{F}^c}$, violating Proposition 2.4; moreover, Theorem 1.1 fails whenever $s > 2^n$ (e.g., at $n = 1, s = 3$ where $|\mathcal{F}| = 1 < \frac{4}{3}$), Theorem 1.2 fails already at $n = 2, s = 4 = 2^n$ (as well as $n = 1, s = 3$), and Theorem 1.3 fails at $n = 1, s = 3$.
  - **Counterexamples (proved under standard Lean axioms):** `Papers.arxiv_2603_18948.not_compls_compl_eq_of_ge_add_two` (Proposition 2.4 for all $s \ge |\alpha| + 2$), `Papers.arxiv_2603_18948.not_card_ge_blst_2018_of_two_pow_lt` (Theorem 1.1 for all $s > 2^{|\alpha|}$), `Papers.arxiv_2603_18948.counterexample_fin_one_three` (Theorem 1.1 at $n = 1, s = 3$), `Papers.arxiv_2603_18948.counterexample_via_kkl_fin_one_three` and `Papers.arxiv_2603_18948.counterexample_via_kkl_fin_two_four` (Theorem 1.2 at $n = 1, s = 3$ and $n = 2, s = 4$), and `Papers.arxiv_2603_18948.counterexample_algebraic_threshold_fin_one_three` (Theorem 1.3 at $n = 1, s = 3$).
  - **Sharp repaired statements:** `Papers.arxiv_2603_18948.card_ge_blst_2018` includes the sharp bound `hsn : s ≤ 2 ^ Fintype.card α`, while `Papers.arxiv_2603_18948.IsMatchingSaturated.compls_compl_eq`, `Papers.arxiv_2603_18948.card_ge_via_kkl`, and `Papers.arxiv_2603_18948.card_ge_algebraic_threshold` include the explicit hypothesis `hsn : s ≤ Fintype.card α + 1`, with all downstream consequences proved in full.

## Module Overview

| Module | Paper Section | Key Declarations (`Papers.arxiv_2603_18948.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2603_18948/Defs.lean` | Section 2 (core definitions) | `Finset.compls`, `Finset.disjSups`, `iterDisjointOcc`, `liftSubtype`, `sectionIn`, `sectionOut`, `image_liftSubtype_sectionOut`, `image_liftSubtype_sectionIn`, `IsMatchingSaturated`, `isMatchingSaturated_iff_no_disjointTuple` |
| `Papers/arxiv_2603_18948/Basic.lean` | Section 2 | `mem_iterDisjointOcc_iff`, `card_disjSups_le_card_compls_inter`, `IsMatchingSaturated.isUpperSet`, `IsMatchingSaturated.compls_compl_eq`, `exists_isMatchingSaturated_domain_witness` |
| `Papers/arxiv_2603_18948/ViaKKL.lean` | Section 3 | `setFamilyBoolSign`, `coordInf_bool_eq_prob_flip`, `kkl_bool_setFamily_bound`, `exists_coordInf_setFamily_ge_kkl`, `kkl_bool_function_bound`, `exists_coord_boundary_ge_kkl`, `exists_coord_boundary_eq_one_ge_kkl`, `exists_coord_sectionOut_le_kkl`, `iterDisjointOcc_sectionOut_subset_compls`, `card_iterDisjointOcc_diversity_bound`, `card_ge_via_kkl_of_section_const`, `card_ge_via_kkl`, `exists_via_kkl_witness`, `counterexample_via_kkl_fin_one_three`, `counterexample_via_kkl_fin_two_four` |
| `Papers/arxiv_2603_18948/PolynomialSpace.lean` | Section 4 (setup) | `binomialThreshold`, `mem_binomialThreshold_filter_iff_real`, `indicatorPoly`, `linearIndependent_indicatorPoly`, `cubeInnerProd`, `decomposedPoly`, `decomposedPoly_innerProd_eq_zero_of_card_lt`, `sum_finrank_span_familyPolyLevel_le`, `disjoint_familyPolyOfSet`, `linearIndependent_chosen_decomposedPoly`, `card_iterDisjointOcc_mul_le_two_pow`, `card_ge_blst_2018`, `not_card_ge_blst_2018_of_two_pow_lt` |
| `Papers/arxiv_2603_18948/AlgebraicBound.lean` | Section 4 (main proof) | `IsMatchingSaturated.isUpperSet_compls_sdiff_univ`, `IsMatchingSaturated.isUpperSet_compls_compl`, `IsMatchingSaturated.isUpperSet_iterDisjointOcc`, `extendDecomp`, `supersetDecompPoly`, `decomposedPoly_mul_eq_zero_of_subset`, `decomposedPoly_mul_initSegFin_eq_zero_of_subset`, `supersetDecompPoly_mul_eq_zero_of_ne`, `supersetDecompPoly_mul_decomposedPoly_eq_zero`, `linearIndependent_supersetDecompPoly`, `finrank_span_familyPolyLevel_ge`, `finrank_span_familyPolyLevel_ge_threshold`, `card_ge_algebraic_threshold`, `exists_algebraic_threshold_witness` |
| `Papers/arxiv_2603_18948/Sharpness.lean` | Section 5 | `sharpFamily`, `isMatchingSaturated_sharpFamily`, `minSectionRatioSharp`, `minSectionRatioSharp_eq`, `tendsto_minSectionRatioSharp`, `tendsto_minSectionRatioSharp'`, `exists_sharpFamily_tendsto_half`, `exists_nontrivial_s3_witness`, `not_compls_compl_eq_of_ge_add_two`, `counterexample_fin_one_three`, `counterexample_algebraic_threshold_fin_one_three`, `counterexample_empty_allowed_fin_three` |

## Theorem & Result Correspondence

| Paper Result | Source Location (`Improved_bound_on_s-saturated_families.tex`) | Lean Declaration (`Papers.arxiv_2603_18948.*`) |
| :--- | :--- | :--- |
| Theorem 1.1 | Lines 143–148 | `card_ge_blst_2018` |
| Theorem 1.2 | Lines 151–160 | `card_ge_via_kkl` (and parametric `card_ge_via_kkl_of_section_const`) |
| Theorem 1.3 | Lines 169–172 | `card_ge_algebraic_threshold` |
| Lemma 2.2 | Lines 212–214 | `card_disjSups_le_card_compls_inter` |
| Proposition 2.3 | Lines 217–219 | `IsMatchingSaturated.isUpperSet` |
| Proposition 2.4 | Lines 224–228 | `IsMatchingSaturated.compls_compl_eq` |
| Theorem 2.5 | Lines 236–247 | `kkl_bool_function_bound`, `kkl_bool_setFamily_bound`, `exists_coordInf_setFamily_ge_kkl` |
| Lemma 2.6 | Lines 288–297 | `exists_coord_boundary_ge_kkl`, `exists_coord_boundary_eq_one_ge_kkl` |
| Claim 3.1 | Lines 329–336 | `iterDisjointOcc_sectionOut_subset_compls` |
| Claim 3.2 | Lines 405–413 | `card_iterDisjointOcc_diversity_bound` |
| Corollary 4.1 | Lines 622–624 | `IsMatchingSaturated.isUpperSet_compls_sdiff_univ`, `IsMatchingSaturated.isUpperSet_compls_compl`, `IsMatchingSaturated.isUpperSet_iterDisjointOcc` |
| Proposition 4.2 | Lines 643–645 | `linearIndependent_indicatorPoly` |
| Claim 4.3 | Lines 662–664 | `decomposedPoly_innerProd_eq_zero_of_card_lt` |
| Claim 4.4 (unlabeled) | Lines 687–689 | `disjoint_familyPolyOfSet` |
| Claim 4.5 | Lines 718–720 | `linearIndependent_chosen_decomposedPoly` |
| Lemma 4.6 | Lines 766–768 | `finrank_span_familyPolyLevel_ge`, `finrank_span_familyPolyLevel_ge_threshold` |
| Proposition 4.7 | Lines 791–793 | `linearIndependent_supersetDecompPoly` |
| Claim 4.8 | Lines 796–798 | `decomposedPoly_mul_eq_zero_of_subset`, `cubeInnerProd_decomposedPoly_eq_zero_of_subset`, `supersetDecompPoly_mul_eq_zero_of_ne`, `cubeInnerProd_supersetDecompPoly_eq_zero_of_ne` |
| Claim 4.9 | Lines 809–812 | `decomposedPoly_mul_initSegFin_eq_zero_of_subset`, `cubeInnerProd_decomposedPoly_initSegFin_eq_zero_of_subset`, `supersetDecompPoly_mul_decomposedPoly_eq_zero`, `cubeInnerProd_supersetDecompPoly_decomposedPoly_eq_zero` |
| Proposition 5.1 | Lines 911–924 | `tendsto_minSectionRatioSharp`, `tendsto_minSectionRatioSharp'`, `exists_sharpFamily_tendsto_half` |
| Claim 5.2 | Lines 958–960 | `isMatchingSaturated_sharpFamily` |
