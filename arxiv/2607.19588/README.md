# On a function related to the Chermak-Delgado measure of a finite group (`arXiv:2607.19588`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Tărnăuceanu, *On a function related to the Chermak-Delgado measure of a finite group* (`arXiv:2607.19588`), proving all definitions, identities, lemmas, theorems, examples, and remarks in `paper.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *On a function related to the Chermak-Delgado measure of a finite group*
- **Author(s)**: Marius Tărnăuceanu
- **Copyright**: Copyright © 2026 Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19588 (`arXiv:2607.19588v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All compiled mathematical claims in `paper.tex` are formalized. The paper's **Open problem** (`paper.tex:112`, determining all positive integers $d$ for which there exists a finite group $G$ with $f(G) = 1 / d$) is an open question posed by the author rather than a claimed result and is not formalized as a theorem.
- **Errata**: None (see [Formalization Notes](#formalization-notes)).

## Module Map

- [../arxiv-2607.19588.lean](Papers/arxiv_2607_19588/) — Root entry module re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2607_19588/Defs.lean) — Definition of `chermakDelgadoRatio`, range $(0, 1]$, abelian characterization, product multiplicativity (Eq. `(1)`, generalized to arbitrary finite groups), Chermak–Delgado lattice properties, identities `(2)` a)–c), and **Lemma 2.2**.
- [Classification.lean](Papers/arxiv_2607_19588/Classification.lean) — **Lemma 2.1**, small-group supersolvability (`|G| ≤ 8`) and solvability (`|G| < 60`), order-$15$ and order-$60$ $A_5$ dichotomy lemmas, and **Theorem 1.1**.
- [Realization.lean](Papers/arxiv_2607_19588/Realization.lean) — Construction and Chermak–Delgado measure of the $p$-group family $G_p^n$ (`RealizationGroup p n`), arbitrary finite product multiplicativity (`chermakDelgadoRatio_pi`), and **Theorem 1.2**.
- [Examples.lean](Papers/arxiv_2607_19588/Examples.lean) — Concrete examples for Theorem 1.1 ($D_8$, $S_3$, $A_4$, $A_5$, $\mathrm{SL}(2, 5)$, and products $G \times A$), largest values $1, 1/4, 1/8, 1/9$, the mixed-exponent example $S_4$ ($f(S_4) = 1/24$), and the extraspecial $p$-group realization remark ($f(P) = 1 / p^{2n}$).

## Paper-to-Lean Correspondence

| Source Reference (`paper.tex`) | Lean Declaration (`Papers.arxiv_2607_19588.*`) | Summary |
| :--- | :--- | :--- |
| Section 1 (`paper.tex:57–66`) | `chermakDelgadoRatio`, `chermakDelgadoRatio_def` | Definition $f(G) = m(G) / \lvert G \rvert^2$ on `Group.maxChermakDelgadoMeasure` |
| Section 1 (`paper.tex:69–72`) | `cd_centralizer_mem`, `cd_centralizer_centralizer`, `cd_min_properties`, `cd_max_properties`, `cd_max_set_eq` | Self-duality, $M(G)$ properties, and $\mathcal{CD}(M) = \mathcal{CD}(G)$ |
| Section 1 (`paper.tex:74`) | `chermakDelgadoRatio_pos`, `chermakDelgadoRatio_le_one`, `chermakDelgadoRatio_mem_Ioc`, `chermakDelgadoRatio_eq_one_iff` | $f(G) \in (0, 1]$ and $f(G) = 1 \iff G$ abelian |
| Eq. `(1)` (`paper.tex:76`) | `chermakDelgadoRatio_prod`, `chermakDelgadoRatio_pi` | $f(G_1 \times G_2) = f(G_1) f(G_2)$ (and finite products) |
| Eq. `(2)` a)–c) (`paper.tex:79–81`) | `chermakDelgadoRatio_eq_inv_index_min_mul_index_max`, `chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq`, `inv_index_center_le_chermakDelgadoRatio` | Index and center identities/bounds for $f(G)$ |
| Lemma 2.1 (`paper.tex:121–127`) | `isSupersolvable_iff_quotient_center`, `isSupersolvable_of_isMulCommutative_of_index_eq_two` | $G$ supersolvable $\iff G/Z(G)$ supersolvable; abelian index-$2$ criterion |
| Lemma 2.2 (`paper.tex:131–136`) | `chermakDelgadoRatio_le_inv_minFac_sq`, `chermakDelgadoRatio_eq_inv_minFac_sq_iff` | $f(G) \le 1/p^2$ for $p = \mathrm{minFac}(\lvert G \rvert)$ and equality condition |
| Theorem 1.1 (`paper.tex:86–93`) | `theorem_1_1`, `isMulCommutative_of_one_fourth_lt_chermakDelgadoRatio`, `chermakDelgadoRatio_eq_one_fourth_iff`, `isSupersolvable_of_one_ninth_lt_chermakDelgadoRatio`, `exists_selfCentralizing_index_three_of_chermakDelgadoRatio_eq_one_ninth`, `isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio`, `chermakDelgadoRatio_eq_one_sixtieth_iff` | Thresholds $1/4$ (abelian), $1/9$ (supersolvable), and $1/60$ (solvable / $A_5$ quotient) |
| Section 1 Examples (`paper.tex:95`) | `chermakDelgadoRatio_dihedralGroup_four`, `chermakDelgadoRatio_perm_fin_three`, `chermakDelgadoRatio_alternatingGroup_fin_four`, `chermakDelgadoRatio_alternatingGroup_fin_five`, `chermakDelgadoRatio_sl2_zmod_five`, `chermakDelgadoRatio_prod_isMulCommutative`, `examples_theorem_1_1_prod` | Values for $D_8$, $S_3$, $A_4$, $A_5$, $\mathrm{SL}(2, 5)$, and products $G \times A$ |
| Section 2 $G_p^n$ (`paper.tex:179–188`) | `RealizationGroup`, `RealizationGroup.natCard_eq`, `RealizationGroup.maxChermakDelgadoMeasure_eq`, `RealizationGroup.chermakDelgadoRatio_eq` | Construction of $G_p^n$ with $\lvert G_p^n \rvert = p^{n+n(n-1)/2}$, $m(G_p^n) = p^{n^2}$, $f(G_p^n) = 1/p^n$ |
| Theorem 1.2 (`paper.tex:100–106`) | `theorem_1_2`, `exists_chermakDelgadoRatio_eq_inv_of_two_le_factorization`, `chermakDelgadoRatio_ne_inv_of_squarefree`, `not_exists_chermakDelgadoRatio_eq_inv_of_squarefree` | Realization for exponents $\ge 2$ (or $d=1$) and non-realization for squarefree $d > 1$ |
| Section 1 Remark (`paper.tex:109`) | `chermakDelgadoRatio_ge_one_ninth_mem`, `largest_chermakDelgadoRatio_values_realized`, `chermakDelgadoRatio_perm_fin_four`, `perm_fin_four_mixed_exponents` | Largest values $1, 1/4, 1/8, 1/9$ and mixed-exponent example $f(S_4) = 1/24$ |
| Section 2 Remark (`paper.tex:196`) | `maxChermakDelgadoMeasure_of_isExtraspecialPGroup`, `chermakDelgadoRatio_of_isExtraspecialPGroup`, `exists_prod_extraspecial_chermakDelgadoRatio_eq_inv` | $f(P) = 1/p^{2n}$ for extraspecial $p$-groups of order $p^{2n+1}$ and even-exponent products |

## Formalization Notes

None. All mathematical statements in `paper.tex` (`arXiv:2607.19588`) hold as stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Typographic note: in the proof of Theorem 1.2(2) at `paper.tex:190`, the prose refers to "item 3 of Theorem 1.2", which is a minor cross-reference slip for item 3 of Theorem 1.1.)*
