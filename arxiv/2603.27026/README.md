# Formalization of *A set theoretic version of equations on groups* (`arXiv:2603.27026v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihai-Silviu Lazorec, *A set theoretic version of equations on groups* (`arXiv:2603.27026v1`).

## Formalization Notes

None.

All numbered results (Theorems 1.1, 1.2, 2.3, 2.6, and 2.8; Lemmas 2.1 and 2.7; Proposition 2.2; Corollaries 2.4 and 2.5) and explicit group witnesses in Mihai-Silviu Lazorec, *A set theoretic version of equations on groups* (`arXiv:2603.27026v1`) hold as stated under the paper's standing assumptions.

## Source & Attribution

- **Title**: *A set theoretic version of equations on groups*
- **Author(s)**: Mihai-Silviu Lazorec
- **Copyright**: Copyright © 2026 Mihai-Silviu Lazorec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27026 (`arXiv:2603.27026v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

For a group $G$, $n \in \mathbb{N}$, and $S \in \mathcal{P}^*(G)$ (nonempty subsets of $G$), write $\mho^{\{n\}}(S) = \{s^n \mid s \in S\}$ and let $N_{n, L} = \{S \in \mathcal{P}^*(G) \mid \mho^{\{n\}}(S) = L\}$ for $L \in \mathcal{P}^*(G)$. A finite group $G$ lies in $\mathcal{D}$ (`IsDivisiblePowerGroup G`) when $|N_{n, L}| \mid |\mathcal{P}^*(G)|^{|L|}$ whenever $n > 0$, $L \in \mathcal{P}^*(G)$, and $N_{n, L} \ne \emptyset$.

All definitions, theorems, lemmas, propositions, corollaries, and explicit counterexamples/witnesses from the compiled preprint `arXiv:2603.27026v1` are formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms:

- **Section 1**: Theorems 1.1 (Frobenius 1903), 1.2 (i) (Iwasaki / Klyachko–Mkrtchyan), and 1.2 (ii) (Snapper), plus the $S_3$ incomparability witness for $|L|$ vs. $\gcd(n, |G|)$.
- **Section 2 (General)**: Lemma 2.1 (i)–(iv), normalizer divisibility and the $S_3$ coset counterexample, Proposition 2.2 (via relative element order $o_L(x)$), Theorem 2.3, Corollary 2.4 (plus the comparison divisibility showing Corollary 2.4 strengthens Theorem 2.3), and Corollary 2.5 (plus the $S_3$ counterexample).
- **Section 2 (Abelian groups & class $\mathcal{D}$)**: Theorem 2.6 on finite abelian groups (`theorem2_6`, `exists_sylow_cyclic_decomposition_theorem2_6`, `finite_abelian_isDivisiblePowerGroup`), the $D_8 \notin \mathcal{D}$ counterexample, complete proof that no non-abelian group of order $< 16$ lies in $\mathcal{D}$ (`not_isDivisiblePowerGroup_of_card_lt_sixteen`), verification that $C_2^2 \rtimes C_4$, $C_4 \rtimes C_4$, $M_{16}$, and $D_8 \circ C_4$ are order-$16$ non-abelian groups in $\mathcal{D}$ (`first_nonabelian_groups_in_classD`), and the $p$-group divisibility criterion $|\Omega_{\{i\}}(G)| \mid |G|$ (`IsDivisiblePowerGroup.natCard_orderDivPowSet_dvd`, `natCard_orderDivPowSet_dvd_of_subgroup_closure`).
- **Section 2 (Extraspecial $p$-groups)**: Classification of finite extraspecial $p$-groups into $M_{p^3}^{\circ k}$, $He_p^{\circ k}$, $D_8^{\circ k}$, and $Q_8 \circ D_8^{\circ (k-1)}$; Lemma 2.7 (i)–(iv) element-order counts; and Theorem 2.8 (a)–(b) classifying all possible values of $|N_{n, L}|$ and proving $G \in \mathcal{D}$ for odd $p$ and $G \notin \mathcal{D}$ for $p = 2$.

### Scope Notes

- **Open Problems 1 & 2**: Open Problem 1 (`normalizerRootSumDivisibilityProperty`) and Open Problem 2 (`IsDivisiblePowerGroup`, `admissiblePairs`) are formulated as predicates and proved in all positive/negative cases established in the paper (`coset_divisibility_implies_normalizer_sum_divisible`, `finite_abelian_isDivisiblePowerGroup`, `theorem2_8_a`, `theorem2_8_b`, etc.); neither open problem is resolved in general.
- **External GAP Searches & Literature Motivation**: The paper remarks that GAP verified Open Problem 1 for groups up to order $255$ and identified the SmallGroup(16, *) examples among order-$16$ groups. While Lean proves that every non-abelian group of order $< 16$ lies outside $\mathcal{D}$ and that the four named order-$16$ groups lie in $\mathcal{D}$, exhaustive SmallGroup database sweeps (up to order $255$, or ruling out all other isomorphism classes of order $16$) are not replicated computationally. The motivating remark referencing regular $p$-groups and odd powerful $p$-groups is captured abstractly by `natCard_orderDivPowSet_dvd_of_subgroup_closure`.

## Module Map

### Paper Modules

- [Papers/arxiv_2603_27026.lean](Papers/arxiv_2603_27026/): Root umbrella module re-exporting the entire formalization.
- [Defs.lean](Papers/arxiv_2603_27026/Defs.lean): $\mathcal{P}^*(A)$, $\mho^{\{n\}}(S)$, $N_{n, L}$, `IsDivisiblePowerGroup`, $\Omega_{\{i\}}(G)$, Theorems 1.1 and 1.2, and the $S_3$ incomparability witness.
- [GeneralEquations.lean](Papers/arxiv_2603_27026/GeneralEquations.lean): Lemma 2.1 (i)–(iv), normalizer divisibility, $S_3$ coset counterexample, Proposition 2.2, Theorem 2.3, and Corollaries 2.4–2.5.
- [AbelianAndClassD.lean](Papers/arxiv_2603_27026/AbelianAndClassD.lean): Open Problem 1, Theorem 2.6, finite abelian $\mathcal{D}$-membership, $D_8$ counterexample, order-$< 16$ / order-$16$ non-abelian groups in $\mathcal{D}$, and $\Omega_{\{i\}}(G)$ divisibility.
- [ExtraspecialEquations.lean](Papers/arxiv_2603_27026/ExtraspecialEquations.lean): Extraspecial $p$-group classification bridge, Lemma 2.7 (i)–(iv), and Theorem 2.8 (a)–(b).
- `## Formalization Notes`: Formalization notes log (`None.`).

### Supporting Group-Theory Library Modules (`PaperLib`)

- `PaperLib.GroupTheory.Order.FrobeniusRoots`: Frobenius's root-counting divisibility, subgroup and normal-subset power-root sums, and relative element orders $o_L(x)$.
- `PaperLib.GroupTheory.PGroup.CentralPower`: Iterated central power $G^{\circ k}$ and central-product API.
- `PaperLib.GroupTheory.PGroup.ExtraspecialClassification`: Odd-prime and $p = 2$ isomorphism classification and exponent/non-isomorphism theorems for finite extraspecial $p$-groups.
- `PaperLib.GroupTheory.PGroup.ExtraspecialOrderCounts`: Element-order counts $n_p(G)$ and $n_{p^2}(G)$ for $He_p^{\circ k}$, $M_{p^3}^{\circ k}$, $D_8^{\circ k}$, and $Q_8 \circ D_8^{\circ (k-1)}$.

## Result Correspondence

| Source result (`arXiv:2603.27026v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| $\mathcal{P}^*(A)$, $\mho^{\{n\}}(S)$, $N_{n,L}$ | `nonemptySubsets`, `nonemptyPowerMap`, `setPowSol`, `natCard_setPowSol_eq_prod` | `Defs.lean` |
| Theorem 1.1 | `theorem1_1` | `Defs.lean` |
| Theorem 1.2 (i), (ii) & $S_3$ witness | `theorem1_2_i`, `theorem1_2_ii`, `incomparability_witness_perm_fin_three` | `Defs.lean` |
| Lemma 2.1 (i)–(iv) | `lemma2_1_i`, `lemma2_1_ii`, `lemma2_1_iii`, `lemma2_1_iv` | `GeneralEquations.lean` |
| Normalizer divisibility & $S_3$ coset witness | `gcd_natCard_normalizer_dvd_natCard_pow_mem_normalizer`, `coset_counterexample_perm_fin_three` | `GeneralEquations.lean` |
| Proposition 2.2 | `proposition2_2` | `GeneralEquations.lean` |
| Theorem 2.3 | `theorem2_3` | `GeneralEquations.lean` |
| Corollary 2.4 & comparison | `corollary2_4`, `theorem2_3_bound_dvd_corollary2_4_bound` | `GeneralEquations.lean` |
| Corollary 2.5 & $S_3$ witness | `corollary2_5`, `corollary2_5_counterexample_perm_fin_three` | `GeneralEquations.lean` |
| Open Problem 1 & coset remark | `normalizerRootSumDivisibilityProperty`, `coset_divisibility_implies_normalizer_sum_divisible` | `AbelianAndClassD.lean` |
| Theorem 2.6 & abelian groups in $\mathcal{D}$ | `theorem2_6`, `exists_sylow_cyclic_decomposition_theorem2_6`, `finite_abelian_isDivisiblePowerGroup` | `AbelianAndClassD.lean` |
| Open Problem 2 ($A_G$, $\mathcal{D}$) & $D_8$ | `admissiblePairs`, `isDivisiblePowerGroup_iff_admissiblePairs`, `dihedralFour_not_isDivisiblePowerGroup` | `AbelianAndClassD.lean` |
| Order $< 16$ & order-$16$ non-abelian groups | `not_isDivisiblePowerGroup_of_card_lt_sixteen`, `first_nonabelian_groups_in_classD` | `AbelianAndClassD.lean` |
| $\Omega_{\{i\}}(G)$ divisibility criterion | `IsDivisiblePowerGroup.natCard_orderDivPowSet_dvd`, `natCard_orderDivPowSet_dvd_of_subgroup_closure` | `AbelianAndClassD.lean` |
| Extraspecial classification & orders | `extraspecial_classify_odd`, `extraspecial_classify_two_centralProduct`, `extraspecial_orderOf_eq_prime_or_sq` | `ExtraspecialEquations.lean` |
| Lemma 2.7 (i)–(iv) | `lemma2_7_i`, `lemma2_7_ii`, `lemma2_7_iii`, `lemma2_7_iv`, `lemma2_7_iv_centralProduct` | `ExtraspecialEquations.lean` |
| Theorem 2.8 (a) & (b) | `theorem2_8_a_i`, `theorem2_8_a_ii`, `theorem2_8_a_isDivisiblePowerGroup`, `theorem2_8_a`, `theorem2_8_b_card`, `theorem2_8_b_not_isDivisiblePowerGroup`, `theorem2_8_b` | `ExtraspecialEquations.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2603_27026'
lake exe axioms --module 'Papers.arxiv_2603_27026'
```
