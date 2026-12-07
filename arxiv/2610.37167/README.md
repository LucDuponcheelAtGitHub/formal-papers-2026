# Notes on Efficient Dominating Sets and Efficient Open Dominating Sets in Circulant Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.37167v2` (`V3-Efficient-dominating-sets-cayley-graph.tex`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms
and zero `sorry`s.

## Formalization Notes

The notes below record formalization choices and version-history observations for Yun-Ping Deng and Xuanlong Ma,
*Notes on efficient dominating sets and efficient open dominating sets in circulant graphs*
(`arXiv:2610.37167v2`, `V3-Efficient-dominating-sets-cayley-graph.tex`).

### 1. Coprimality Hypothesis in Section 4, Theorem 4.5 (label `dl-3.11`)(i)

- **Source location**: Section 4 (*Efficient open dominating sets*), Theorem 4.5 (label `dl-3.11`) of `V3-Efficient-dominating-sets-cayley-graph.tex` (`arXiv:2610.37167v2`).
- **Context (`v2` vs `v3`)**: In `arXiv:2610.37167v2`, Theorem 4.5 (label `dl-3.11`) states:
  > Let $S$ be an inverse-closed subset of $\mathbb{Z}_n \setminus \{0\}$ such that $|S|$ divides $n$ and $|S|$ is relatively prime to $\frac{n}{|S|}$. Suppose that $\mathrm{Cay}(\mathbb{Z}_n, S)$ admits an efficient open dominating set. Then the set $\mathbb{D}$ of all efficient open dominating sets of $\mathrm{Cay}(\mathbb{Z}_n, S)$ satisfies:
  > (i) $\{i + |S|\mathbb{Z}_n : i = 0, 1, \dots, |S|-1\} \subseteq \mathbb{D} \subseteq \{\{i + k_i \frac{n}{|S|} : i = 0, 1, \dots, \frac{n}{|S|}-1\} : \forall k_i \in \{0, 1, \dots, |S|-1\}\}$;
  > (ii) For any $D \in \mathbb{D}$, $l \in \mathbb{Z}_n$, and any integer $k$ relatively prime to $|D|$, the set $kD + l \in \mathbb{D}$.

  In the earlier preprint `arXiv:2610.37167v2`, the coprimality hypothesis $\gcd(|S|, \frac{n}{|S|}) = 1$ was omitted from the statement of Theorem 4.5 (label `dl-3.11`), without which both inclusions in part (i) fail even under all standing assumptions of Section 1 ($n \ge 1$, $0 \notin S$, $-S = S$, and existence of an efficient open dominating set). In `arXiv:2610.37167v2`, the authors added the hypothesis that $|S|$ divides $n$ and is relatively prime to $\frac{n}{|S|}$.
- **Formalized counterexamples demonstrating necessity of coprimality** (`Papers/arxiv_2610_37167/EfficientOpenDominating.lean`, under `namespace Papers.arxiv_2610_37167`):
  1. `counterexample_dl_3_11_c4`: Take $n = 4$ and $S = \{1, 3\} \subseteq \mathbb{Z}_4 \setminus \{0\}$ ($-S = S$, $|S| = 2$, $\gcd(2, 2) = 2$). The circulant graph $\mathrm{Cay}(\mathbb{Z}_4, S) \cong C_4$ admits the efficient open dominating set $D = \{0, 1\}$, yet the coset $0 + |S|\mathbb{Z}_4 = \{0, 2\}$ is not an efficient open dominating set of $\mathrm{Cay}(\mathbb{Z}_4, S)$, showing that the first inclusion in (i) fails without coprimality.
  2. `counterexample_dl_3_11_c8`: Take $n = 8$ and $S = \{1, 7\} \subseteq \mathbb{Z}_8 \setminus \{0\}$ ($-S = S$, $|S| = 2$, $\gcd(2, 4) = 2$). The circulant graph $\mathrm{Cay}(\mathbb{Z}_8, S) \cong C_8$ admits the efficient open dominating set $D = \{0, 1, 4, 5\}$. Here both inclusions in (i) fail without coprimality: $0 + |S|\mathbb{Z}_8 = \{0, 2, 4, 6\}$ is not an efficient open dominating set, and $D$ does not have the form $\{i + k_i \cdot 4 : i = 0, 1, 2, 3\}$ because $0 \equiv 4 \pmod 4$.
- **Formalized statements**:
  - Part (ii) holds without the coprimality assumption (proved unconditionally in `zsmul_add_mem_isEfficientOpenDominatingSet`).
  - Under the coprimality hypothesis `Nat.Coprime S.ncard (n / S.ncard)` (as in `arXiv:2610.37167v2`), `structure_of_isEfficientOpenDominatingSet_circulantGraph` proves both (i) and (ii) (deriving `S.ncard ∣ n` from the existence of an efficient open dominating set).

## Source & Attribution

- **Title**: *Notes on efficient dominating sets and efficient open dominating sets in circulant graphs*
- **Author(s)**: Yun-Ping Deng, Xuanlong Ma
- **Copyright**: Copyright © 2026 Yun-Ping Deng, Xuanlong Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37167 (`arXiv:2610.37167v2`, version 3); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- Every definition, proposition, lemma, theorem, and corollary in Sections 1–4 of
  `V3-Efficient-dominating-sets-cayley-graph.tex` is formalized in
  `namespace Papers.arxiv_2610_37167` on canonical `Mathlib` and `PaperLib` carriers
  (`SimpleGraph.addCayley`, `SimpleGraph.circulantGraph`, `SimpleGraph.IsEfficientDominatingSet`,
  `SimpleGraph.IsEfficientOpenDominatingSet`, `AddAction.stabilizer`, `Set.IsAddPeriodic`,
  `Set.IsAddAperiodic`, `AddSubgroup.IsComplement`) under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Generalizations**:
  - Theorem 3.1 (label `dl-3.1`) and Theorem 4.1 (label `dl-3.6`) hold without the proper-subset
    assumption $D \subsetneq \mathbb{Z}_n$; the main theorems omit it, and
    `exists_nonempty_circulantGraph_isEfficientDominatingSet_iff` additionally records the nonempty
    connection-set variant under $D \subsetneq \mathbb{Z}_n$.
  - Theorem 3.5 (label `dl-3.5`) drops the redundant periodicity requirement $|A| > 1$ (subsuming
    the aperiodic case $m = 1$), while `witness_dl_3_5_zmod_12` verifies all hypotheses in the
    genuine periodic case $m = 2 > 1$ (`S₀.IsAddPeriodic`) on $\mathbb{Z}_{12}$.
- **Note**: In `arXiv:2610.37167v2`, Section 4, Theorem 4.5 (label `dl-3.11`)(i) omitted the coprimality
  condition $\gcd(|S|, n / |S|) = 1$, which is now included in `arXiv:2610.37167v2`. Part (ii) holds
  unconditionally, `structure_of_isEfficientOpenDominatingSet_circulantGraph` proves both (i) and (ii)
  under `Nat.Coprime S.ncard (n / S.ncard)`, and `counterexample_dl_3_11_c4` / `counterexample_dl_3_11_c8`
  verify the failure of (i) without coprimality. See `## Formalization Notes`.

## Module & Theorem Mapping

| Source item (`V3-Efficient-dominating-sets-cayley-graph.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 1 & 3 opening | `Preliminaries.lean` | `card_eq_of_isEfficientDominatingSet_circulantGraph`, `card_eq_of_isEfficientOpenDominatingSet_circulantGraph`, `induce_matching_and_even_ncard_of_isEfficientOpenDominatingSet_circulantGraph` |
| Prop. 2.1 (label `pr-2.1`) | `Preliminaries.lean` | `isComplement_iff_add_eq_and_sub_inter`, `isComplement_iff_add_eq_and_ncard_mul_finite`, `isComplement_iff_sub_inter_and_ncard_mul_finite` |
| Lem. 2.2 (label `yl-2.2`) | `Preliminaries.lean` | `isEfficientDominatingSet_cayley_iff_isComplement` |
| Stability & Lem. 2.3 (label `yl-2.3`) | `Preliminaries.lean` | `eq_biUnion_coset_stabilizer`, `isComplement_insert_zero_iff_quotient_stabilizer` |
| Lem. 2.4 (label `yl-2.4`) | `Preliminaries.lean` | `isComplement_zsmul_of_isCoprime_ncard` |
| Lem. 2.5 (label `yl-2.5`) | `Preliminaries.lean` | `exists_coset_isEfficientDominatingSet_circulantGraph_iff` |
| Lem. 2.6 (label `yl-2.6`) | `Preliminaries.lean` | `isEfficientOpenDominatingSet_cayley_iff_isComplement` |
| Lem. 2.7 (label `yl-2.7`) | `Preliminaries.lean` | `exists_coset_isEfficientOpenDominatingSet_circulantGraph_iff` |
| Thm. 3.1 (label `dl-3.1`) | `EfficientDominating.lean` | `exists_circulantGraph_isEfficientDominatingSet_iff`, `exists_nonempty_circulantGraph_isEfficientDominatingSet_iff` |
| Thm. 3.2 (label `dl-3.2`) | `EfficientDominating.lean` | `exists_isEfficientDominatingSet_circulantGraph_iff` |
| Cor. 3.3 (label `co-3.3`) | `EfficientDominating.lean` | `exists_isEfficientDominatingSet_circulantGraph_iff_exists_addSubgroup`, `coset_isEfficientDominatingSet_of_exists_circulantGraph` |
| Thm. 3.4 (label `dl-3.4`) | `EfficientDominating.lean` | `structure_of_isEfficientDominatingSet_circulantGraph`, `witness_dl_3_4_zmod_6` |
| Thm. 3.5 (label `dl-3.5`) | `EfficientDominating.lean` | `exists_isEfficientDominatingSet_circulantGraph_periodic_iff`, `witness_dl_3_5_zmod_12` |
| Thm. 4.1 (label `dl-3.6`) | `EfficientOpenDominating.lean` | `exists_circulantGraph_isEfficientOpenDominatingSet_iff` |
| Thm. 4.2 (label `dl-3.7`) | `EfficientOpenDominating.lean` | `exists_isEfficientOpenDominatingSet_circulantGraph_iff`, `witness_dl_3_7_zmod_6` |
| Cor. 4.3 (first label `co-3.8`) | `EfficientOpenDominating.lean` | `exists_isEfficientOpenDominatingSet_circulantGraph_iff_exists_addSubgroup`, `not_exists_or_exists_addSubgroup_isEfficientOpenDominatingSet_circulantGraph` |
| Cor. 4.4 (second label `co-3.8`) | `EfficientOpenDominating.lean` | `exists_isEfficientOpenDominatingSet_addCayley_pi_iff`, `exists_isEfficientOpenDominatingSet_addCayley_fin_pi_iff`, `witness_co_4_4_fin_pi` |
| Thm. 4.5 (label `dl-3.11`) | `EfficientOpenDominating.lean` | `zsmul_add_mem_isEfficientOpenDominatingSet`, `structure_of_isEfficientOpenDominatingSet_circulantGraph`, `counterexample_dl_3_11_c4`, `counterexample_dl_3_11_c8` |

General graph domination, subset direct sums, translation periodicity, Sands' coprime multiplier
theorem, and Cayley/circulant graph bridges reside in `PaperLib.Combinatorics.Domination.Efficient`.

## Building & Checking

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2610_37167'
```
