# Subregular Expressions and Their Expressive Power (`arXiv:2608.24244`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Kutrib and Matthias Wendlandt, *Subregular Expressions and Their
Expressive Power* (`arXiv:2608.24244`, `DOI: 10.4204/EPTCS.451.2`). All numbered theorems
(Theorems 1–16 and Corollary 11), structural collapses, Figure 1 and Figure 2 hierarchy relations,
and witness audits of Tables 1 and 2 are formalized unconditionally under standard Lean axioms,
with verified formalization notes and repairs recorded below where compiled source claims require
refinement.

## Source & Attribution

- **Title**: *Subregular Expressions and Their Expressive Power*
- **Author(s)**: Martin Kutrib, Matthias Wendlandt
- **Copyright**: Copyright © 2026 Martin Kutrib, Matthias Wendlandt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24244 (`arXiv:2608.24244v1`); DOI: https://doi.org/10.4204/EPTCS.451.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Upstream Reuse

All declarations live in `namespace Papers.arxiv_2608_24244` and are re-exported from
`Papers/arxiv_2608_24244.lean`. The formalization builds directly on canonical upstream carriers:

- `Language α`, `Language.IsRegular`, and `RegularExpression α` from
  `Mathlib.Computability.Language`, `Mathlib.Computability.RegularExpressions`, and
  `Cslib.Computability.Languages.RegularLanguage`;
- `Cslib.Language.IsStarFree` from `CslibFrontier.Computability.Languages.StarFree` (bridged 1:1
  with `langClass α {Op.union, Op.concat, Op.compl}` via
  `langClass_union_concat_compl_eq_starFree`).

### Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_24244/Defs.lean` | Subregular expression AST (`Op`, `SubregularExpr`), evaluation `eval`, operator counts, `langClass`, `concatBoundedClass`, `pullback`, regularity and star-free bridges, De Morgan identities, `FIN` and `FIN ∪ COFIN` collapses. |
| `Papers/arxiv_2608_24244/ConcatHierarchy.lean` | Theorems 1, 2, and 3 (`ℒ_{(∪, *)} ⊂ REG`, strict concatenation hierarchy `ℒ_{(∪, *)}^k ⊂ ℒ_{(∪, *)}^{k+1}`, normal form for `ℒ_{(∪, *)}` and literal-statement counterexample). |
| `Papers/arxiv_2608_24244/TwoOpStructure.lean` | Theorems 4, 5, 6, and 7 (`ℒ_{(·, ᶜ)} ⊂ SF`, normal form and 3-op bound for `ℒ_{(*, ᶜ)}`, normal form for `ℒ_{(∩, *)}`, finite generation of unary `ℒ_{(∩, *)}`). |
| `Papers/arxiv_2608_24244/TwoOpUnary.lean` | Unary characterizations (`SF = FIN ∪ COFIN = ℒ_{(·, ᶜ)}`), Figure 1 unary inclusions, Theorem 9, and unary incomparability of `ℒ_{(·, ᶜ)}` and `ℒ_{(∪, *)}`. |
| `Papers/arxiv_2608_24244/TwoOpWitnesses.lean` | Table 1 Rows 1–3 witness proofs, discrepancies, and repaired separators. |
| `Papers/arxiv_2608_24244/TwoOpComparison.lean` | Table 1 Rows 4–5 witness proofs, Theorem 8 (pairwise incomparability of the four main two-operation classes), and `ℒ_{(∩, *)}` incomparabilities. |
| `Papers/arxiv_2608_24244/ThreeOpUnary.lean` | Theorem 10, Werner's unary theorem, Corollary 11, Theorem 12, Schur's theorem for unary stars, and Theorems 13–16 (`ℒ_{(∪, *, ∩)} = Γ_∪(𝒰)`, `ℒ_{(∪, *, ᶜ)} = UKF`). |
| `Papers/arxiv_2608_24244/ThreeOpComparison.lean` | Figure 2 inclusions and incomparabilities, full Table 2 witness audit, and resolution of the open problem comparing `ℒ_{(·, *, ∩)}` and `ℒ_{(·, *, ᶜ)}`. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_24244.*`) |
| :--- | :--- |
| §2 Definitions (`main.tex:175-267`) | `Op`, `SubregularExpr`, `eval`, `concatCount`, `langClass`, `concatBoundedClass`, `finLangs`, `cofinLangs` |
| §2–3 Regularity & Star-free bridges (`main.tex:247-267, 412-422`) | `langClass_union_concat_star_eq_regular`, `langClass_union_concat_compl_eq_starFree`, `langClass_union_concat_compl_eq_inter_concat_compl`, `langClass_union_star_compl_eq_inter_star_compl` |
| §3–4 Collapses to `FIN` & `FIN ∪ COFIN` (`main.tex:272-298, 638-650, 845-867`) | `langClass_union_concat_eq_fin`, `langClass_union_inter_eq_fin`, `langClass_concat_inter_eq_fin`, `langClass_union_concat_inter_eq_fin`, `langClass_union_compl_eq_fin_union_cofin`, `langClass_inter_compl_eq_fin_union_cofin`, `langClass_union_inter_compl_eq_fin_union_cofin` |
| Theorem 1 (`main.tex:337-365`) | `b_aa_star_notMem_unionStar`, `unionStar_ssubset_regular` |
| Theorem 2 (`main.tex:366-381`) | `concatBoundedClass_ssubset_succ` |
| Theorem 3 (`main.tex:382-390`) | `mem_unionStar_iff`, `nil_mem_of_infinite_mem_unionStar`, `not_unionStar_normalForm_literal` |
| §3 Concatenation–star facts (`main.tex:392-406`) | `kstar_list_eq_prod_kstar`, `pow_union_pow_notMem_concatStar`, `isRegular_eq_finite_union_concatStar` |
| Theorem 4 (`main.tex:443-467`) | `sameEndLang`, `sameEndLang_mem_starFree`, `sameEndLang_notMem_concatCompl`, `concatCompl_ssubset_starFree` |
| Theorem 5 (`main.tex:468-487`) | `kstar_compl_seven_eq_three`, `starCompl_normalForm`, `starCompl_atMost_three_ops`, `starCompl_dichotomy` |
| Theorem 6 (`main.tex:488-503`) | `mem_interStar_iff`, `kstar_eq_self_of_infinite_mem_interStar` |
| Theorem 7 (`main.tex:504-514`) | `unary_submonoid_finitely_generated`, `mem_interStar_unary_iff` |
| Theorem 8 & Table 1 (`main.tex:664-781`) | `twoOp_pairwise_incomparable`, `twoOp_interStar_incomparable_others`, `table1_row1_separations`, `table1_row2_repaired`, `table1_row3a`, `table1_row3b`, `table1_row3c`, `compl_a_top_a_mem_concatCompl`, `compl_a_top_a_notMem_unionStar_and_starCompl`, `table1_row4b`, `table1_row5a`, `table1_row5b` |
| §3.1 Unary two-op relations & Fig. 1 (`main.tex:524-635, 782-818`) | `unary_starFree_eq_fin_union_cofin`, `unary_concatCompl_eq_fin_union_cofin`, `unary_concatCompl_ssubset_concatStar`, `unary_concatCompl_ssubset_starCompl`, `unary_concatCompl_incomparable_unionStar`, `unary_cofin_mem_nil_subset_unionStar` |
| Theorem 9 (`main.tex:819-842`) | `unary_interStar_ssubset_unionStar`, `unary_interStar_ssubset_concatStar`, `unary_interStar_ssubset_starCompl` |
| Theorem 10 (`main.tex:884-902`) | `unary_concatStarInter_periodic`, `singleton_a_union_mult_notMem_concatStarInter_unary`, `singleton_a_union_mult_notMem_concatStarInter` |
| Werner (2013) unary theorem (`main.tex:877-883`) | `unary_isRegular_ultimatelyPeriodic`, `unary_isRegular_mem_concatStarCompl` |
| Corollary 11 (`main.tex:903-909`) | `unary_concatStarInter_ssubset_concatStarCompl` |
| Theorem 12 (`main.tex:913-956`) | `empty_union_sameEndLang_bool_eq`, `empty_union_sameEndLang_notMem_concatStarCompl`, `concatStarCompl_ssubset_regular` |
| Theorem 13 (`main.tex:975-978`) | `stretch`, `ufam`, `gammaUnionUfam`, `unary_kstar_mem_ufam`, `mem_unionStarInter_unary_iff` |
| Theorem 14 (`main.tex:984-990`) | `residue_union_empty_notMem_unionStarInter` |
| Theorem 15 (`main.tex:998-1001`) | `unary_unionStarInter_ssubset_unionStarCompl` |
| Theorem 16 (`main.tex:1012-1014`) | `Ukf`, `mem_ukf_iff_dnf`, `mem_unionStarCompl_unary_iff` |
| §4.1 Fig. 2 & Table 2 (`main.tex:1018-1292`) | `unionStarInter_ssubset_unionStarCompl`, `unary_starFree_ssubset_unionStarCompl`, `unary_starFree_ssubset_concatStarCompl`, `unary_starFree_ssubset_concatStarInter`, `starFree_incomparable_concatStarCompl`, `starFree_incomparable_unionStarInter`, `concatStarInter_not_subset_starFree`, `concatStarInter_incomparable_unionStarInter`, `concatStarInter_incomparable_concatStarCompl` |

## Formalization Notes

During formalization against `main.tex` (`arXiv:2608.24244v1`),
several source statements and table witnesses were found to need refinement under the paper's
definitions; each discrepancy below is backed by a compiling public theorem under standard Lean
axioms:

1. **Theorem 3 normal form for `ℒ_{(∪, *)}` (`main.tex:382-390`)**: The stated normal form
   `⋃_{i=1}^k F_i*` omits a possible unstarred finite summand `F₀`. Any union of Kleene stars is
   either empty or contains `λ`, whereas `{a} ∪ {aa}* ∈ ℒ_{(∪, *)}` contains `[a]` and no higher
   odd-length words; `Papers.arxiv_2608_24244.not_unionStar_normalForm_literal` proves that
   `{a} ∪ {aa}*` cannot be written as `⋃_{i=1}^k F_i*`. The sharp normal form
   `F₀ ∪ ⋃_{i=1}^k F_i*` (with `F₀` and each `F_i` finite) is proved in
   `Papers.arxiv_2608_24244.mem_unionStar_iff`.

2. **Unary comparison of `ℒ_{(·, ᶜ)}` and `ℒ_{(∪, *)}` (`main.tex:804-806`, Fig. 1
   `main.tex:622-624`)**: The text and Figure 1 assert a unary inclusion
   `ℒ_{(·, ᶜ)} ⊂ ℒ_{(∪, *)}`. However, every infinite language in `ℒ_{(∪, *)}` contains the empty
   word `λ` (`Papers.arxiv_2608_24244.nil_mem_of_infinite_mem_unionStar`), whereas
   `a⁺ = {λ}ᶜ ∈ ℒ_{(·, ᶜ)}` does not (`Papers.arxiv_2608_24244.unary_nonempty_notMem_unionStar`).
   Consequently, unary `ℒ_{(·, ᶜ)}` and `ℒ_{(∪, *)}` are incomparable
   (`Papers.arxiv_2608_24244.unary_concatCompl_incomparable_unionStar`), while every cofinite
   unary language containing `λ` does belong to `ℒ_{(∪, *)}`
   (`Papers.arxiv_2608_24244.unary_cofin_mem_nil_subset_unionStar`).

3. **De Morgan identity typo in Section 4 (`main.tex:861`)**: The opening paragraph of Section 4
   writes `ℒ_{(∪, *, ᶜ)} = ℒ_{(∩, ·, ᶜ)}` in place of `ℒ_{(∩, *, ᶜ)}` (correctly printed in
   Figure 2, `main.tex:1196-1198`). The equality `ℒ_{(∪, *, ᶜ)} = ℒ_{(∩, *, ᶜ)}` is proved in
   `Papers.arxiv_2608_24244.langClass_union_star_compl_eq_inter_star_compl`.

4. **Table 1 witness refinements (`main.tex:683-781`; Theorem 8 holds as stated)**:
   - *Row 1 (`main.tex:691-701`)*: `L_k = {a^(km) | m ≥ 0} ∪ {b^(kn) | n ≥ 0}` separates
     `ℒ_{(∪, *)}` from `ℒ_{(·, ᶜ)}` for `k ≥ 2` (`Papers.arxiv_2608_24244.table1_row1_separations`),
     whereas for `k = 1`, `{a}* ∪ {b}* ∈ ℒ_{(·, ᶜ)}`
     (`Papers.arxiv_2608_24244.aStar_union_bStar_mem_concatCompl`).
   - *Row 2 (`main.tex:703-712`)*: `{a b^n | n ≥ 1}` lies in `ℒ_{(·, ᶜ)}`
     (`Papers.arxiv_2608_24244.abPlus_mem_concatCompl`). Replacing it with
     `{a (bb)^n | n ≥ 1} = {[a, b, b]} · {[b, b]}*` separates `ℒ_{(·, *)}` from all four other
     classes (`Papers.arxiv_2608_24244.table1_row2_repaired`).
   - *Row 4a (`main.tex:744-750`)*: Under finite-language literals (`main.tex:238, 410`),
     `(a {a, b}* a)ᶜ` belongs to `ℒ_{(·, *)}` as `({b}{a}*)* · {λ, a} · ({a}*{b})*`
     (`Papers.arxiv_2608_24244.compl_a_top_a_mem_concatStar`), while still separating
     `ℒ_{(·, ᶜ)}` from `ℒ_{(∪, *)}` and `ℒ_{(*, ᶜ)}`
     (`Papers.arxiv_2608_24244.compl_a_top_a_notMem_unionStar_and_starCompl`). The separation
     `ℒ_{(·, ᶜ)} ⊈ ℒ_{(·, *)}` is instead witnessed by `{a}* ∪ {b}*`
     (`Papers.arxiv_2608_24244.aStar_union_bStar_mem_concatCompl`,
     `Papers.arxiv_2608_24244.pow_union_pow_notMem_concatStar`).

5. **Table 2 witness refinements (`main.tex:1030-1142`) and resolution of the `ℒ_{(·, *, ∩)}` vs
   `ℒ_{(·, *, ᶜ)}` open problem (`main.tex:908-909, 1323-1331`)**:
   - *Row 1 (`main.tex:1038-1047`) & Fig. 2 (`main.tex:1227-1228`)*: The star-free language
     `L = 1 + sameEndLang α` (for `Bool`, `{λ} ∪ a {a, b}* a ∪ b {a, b}* b`) lies outside
     `ℒ_{(·, *, ᶜ)}` (Theorem 12,
     `Papers.arxiv_2608_24244.empty_union_sameEndLang_notMem_concatStarCompl`), **but belongs to
     `ℒ_{(·, *, ∩)}`** via intersecting forward and reverse products of `({c} · Σ* · {c})*` over
     all `c : α` (`Papers.arxiv_2608_24244.empty_union_sameEndLang_mem_concatStarInter`).
     Together with `(Σ³ · (Σ²)*)ᶜ ∈ ℒ_{(·, *, ᶜ)} \ ℒ_{(·, *, ∩)}`
     (`Papers.arxiv_2608_24244.len_one_or_even_mem_concatStarCompl_notMem_concatStarInter`),
     this resolves the open problem posed at `main.tex:908-909, 1323-1331`: over every finite
     alphabet with at least two symbols, `ℒ_{(·, *, ∩)}` and `ℒ_{(·, *, ᶜ)}` are incomparable
     (`Papers.arxiv_2608_24244.concatStarInter_incomparable_concatStarCompl`). For the
     `ℒ_{(∪, ·, ᶜ)}` vs `ℒ_{(·, *, ∩)}` comparison of Figure 2 (`main.tex:1227-1228`),
     `ℒ_{(·, *, ∩)} ⊈ ℒ_{(∪, ·, ᶜ)}` is proved in
     `Papers.arxiv_2608_24244.concatStarInter_not_subset_starFree`, while the reverse direction
     `ℒ_{(∪, ·, ᶜ)} ⊈ ℒ_{(·, *, ∩)}` is not established by the Table 2 Row 1 witness and is left
     unclaimed here.
   - *Rows 2.1 & 3.1 (`main.tex:1072-1077, 1087-1092`)*: `{(aa)^n | n ≥ 0}` belongs to
     `ℒ_{(·, *, ᶜ)}` (`Papers.arxiv_2608_24244.even_a_mem_concatStarCompl`); it separates
     `ℒ_{(∪, *, ∩)}` and `ℒ_{(∪, *, ᶜ)}` from `ℒ_{(∪, ·, ᶜ)}`, not from `ℒ_{(·, *, ᶜ)}`.
   - *Rows 2.2 & 3.2 (`main.tex:1081-1084, 1096-1099`)*: Over a unary alphabet,
     `{a} ∪ {a^(5n) | n ≥ 0}` belongs to `ℒ_{(·, *, ᶜ)}` by Werner's theorem
     (`Papers.arxiv_2608_24244.unary_a_union_mult5_mem_concatStarCompl`); it separates from
     `ℒ_{(·, *, ∩)}` (Theorem 10), not from `ℒ_{(·, *, ᶜ)}`.
   - *Rows 4.1 & 5.1 (`main.tex:1103-1108, 1119-1124`)*: `{a^m b^n | m, n ≥ 0} = {a}* · {b}*` is
     star-free (`Papers.arxiv_2608_24244.aStar_mul_bStar_mem_starFree`); `{(aa)^n | n ≥ 0}`
     instead separates `ℒ_{(·, *, ∩)}` and `ℒ_{(·, *, ᶜ)}` from `ℒ_{(∪, ·, ᶜ)}`
     (`Papers.arxiv_2608_24244.pow_kstar_notMem_starFree`).
   - *Rows 4.2 & 5.2 (`main.tex:1112-1115, 1128-1131`)*: `{a b^n | n ≥ 0}` is outside
     `ℒ_{(∪, *, ∩)}` (`Papers.arxiv_2608_24244.a_bStar_notMem_unionStarInter`), whereas for any
     `a ≠ b`, `{a b^n | n ≥ 0}` belongs to `ℒ_{(∪, *, ᶜ)}` by splitting on the parity of `n`
     (`Papers.arxiv_2608_24244.a_bStar_mem_unionStarCompl`).
