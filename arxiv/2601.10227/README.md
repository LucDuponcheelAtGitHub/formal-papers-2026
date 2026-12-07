# Unrefinable Partitions into Distinct Parts and Numerical Semigroups (`arXiv:2601.10227v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Lorenzo Campioni, *Unrefinable Partitions into Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`).

## Source & Attribution

- **Title**: *Unrefinable Partitions into Distinct Parts and Numerical Semigroups*
- **Author(s)**: Lorenzo Campioni
- **Copyright**: Copyright © 2026 Lorenzo Campioni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10227 (`arXiv:2601.10227v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2601_10227`, re-exported by `Papers/arxiv_2601_10227.lean`.
- Every formalizable definition, lemma, proposition, theorem, corollary, worked example, and diagram construction in `main.tex` (`arXiv:2601.10227v1`) is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.
- Statement discrepancies and boundary cases in `arXiv:2601.10227v1` — together with compiling counterexamples on the canonical carriers and sharp repaired statements — are documented in [Formalization Notes](#formalization-notes). (In `main.tex:150-152`, , the non-minimal missing-part restriction `\mu_i ≠ \mathrm{mex}(\lambda)` from `main.tex:164` is made explicit in `notMem_parts_of_modEq_missingPart`.)

## Canonical Shared Carriers

The formalization states definitions and theorems directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Distinct integer partitions and statistics: `Nat.Partition`, `Nat.Partition.distincts`, `Nat.Partition.largestPart`, `Nat.Partition.numDistinctParts`, and `Nat.Partition.mex`.
- Young diagrams and hook lengths: `YoungDiagram`, `TauCeti.shapePartition`, `YoungDiagram.armLength`, `YoungDiagram.legLength`, `YoungDiagram.hookLength`, `YoungDiagram.betaSet`, and `YoungDiagram.ofBetaSet`.
- Numerical semigroups and invariants: `Nat.setGcd`, `AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.numericalGaps`, `AddSubmonoid.numericalGenus`, `AddSubmonoid.numericalConductor`, `AddSubmonoid.numericalFrobenius`, `AddSubmonoid.numericalMultiplicity`, `AddSubmonoid.aperySet`, `AddSubmonoid.IsSymmetricNumerical`, `AddSubmonoid.minimalGenerators`, and `AddSubmonoid.embeddingDimension`.

## Module Map

| Module | Source Coverage (`main.tex`, `arXiv:2601.10227v1`) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §2.1 (`L82-103`): Defs 1–2, Lemma 1 | `missingParts`, `distinctMex`, `IsRefinable`, `IsUnrefinable`, `isUnrefinable_of_card_missingParts_le_one` |
| `UnrefinablePartitions.lean` | §2.1 (`L94-152`): Def 3, Cor 1, Lemma 2, Prop 1, Remark | `triangularNumber`, `completePartition`, `nearCompletePartition`, `unrefinablePartitions_nonempty`, `card_missingParts_le_half_largestPart`, `smallestRefinablePart_eq_add_missingParts`, `notMem_parts_of_modEq_missingPart` |
| `ForbiddenVector.lean` | §2.1 (`L156-204`): Def 4 | `forbiddenProgressionStep`, `forbiddenMixedSumStep`, `forbiddenClosure`, `forbiddenVector`, `forbiddenClosure_idem` |
| `ForbiddenVectorEval.lean` | §2.1 (`L156-204`): computable mirror of `forbiddenVector` | `evalVectorOfList`, `RepVec`, `forbiddenVector_eq_of_sorted`, `list_ofFn_forbiddenVector_eq` |
| `ForbiddenVectorInvariants.lean` | §2.1 (`L156-204`): structural invariants of `forbiddenVector` | `forbiddenVector_le_of_mem_missingParts`, `forbiddenVector_mod_and_gt`, `forbiddenVector_add_le`, `forbiddenVector_two_mul_le` |
| `UnrefinableSequences.lean` | §2.1 (`L202-351`): Examples 1–3, Defs 5–6, Lemma 3 | `isUnrefinable_iff_lt_forbiddenVector`, `example1_refinable`, `example1_unrefinable`, `IsUnrefinableSet`, `IsUnrefinableSequence`, `odd_isUnrefinableSequence`, `IsSaturatedForbiddenVector`, `lemma3_saturated_and_finite_of_coprime`, `isSaturatedForbiddenVector_iff_setGcd_eq_one`, `isSaturatedForbiddenVector_iff_forall_extension_finite` |
| `NumericalSemigroups.lean` | §2.2 (`L359-412`): Defs 7–9, Examples 4–5, Lemma 4 | `IsNumericalSet`, `IsMinimalGeneratingSet`, `existsUnique_isMinimalGeneratingSet`, `embeddingDimension_exampleSemigroup390`, `isNumericalSemigroup_closure_iff_setGcd`, `aperySet_eq_insert_zero_sInf`, `aperySet_exampleSemigroup390_three` |
| `KeithNathYoung.lean` | §2.2 (`L414-522`): Keith–Nath diagram `Y_S`, Def 10, Prop 2, Examples 6–7 | `numericalSetDiagram`, `numericalSetEquivYoungDiagram`, `numericalSetEquivPartition`, `hookLength_firstCol_numericalSetDiagram`, `hookLength_topRow_numericalSetDiagram`, `exists_isNumericalSemigroup_iff_hookLength_mem_betaSet`, `hookLengths_diagram_exampleSemigroup390` |
| `SemigroupSymmetry.lean` | §2.2 & §3 (`L524-554, 570`): Def 11, Lemma 5, `λ ↔ S_λ` bridge | `isSymmetricNumerical_iff_odd_and_gaps`, `IsPseudoSymmetricNumerical`, `isSymmetricNumerical_iff_genus_eq`, `isPseudoSymmetricNumerical_iff_genus_eq`, `partitionNumericalSet`, `numericalSemigroupPartition` |
| `MaximalPartitionFamilies.lean` | §3 (`L637-642, 749-769`): Def 12 (`\bar{U}`), Def 13, Prop 4 families | `IsMaxMissingUnrefinable`, `IsMaximalUnrefinable`, `maximalUnrefinablePartitions_nonempty`, `tildePi`, `doubleTailPartition`, `oddTailPartition`, `widehatUSet`, `repairedWidehatUSet` |
| `MaximalWeightBounds.lean` | §3 (`L757-776`): weight lower bounds and maximality of exceptional families | `weight_ge_of_isUnrefinable`, `tildePi_isMaximalUnrefinable`, `doubleTailPartition_isMaximalUnrefinable`, `oddTailPartition_isMaximalUnrefinable`, `repairedWidehatUSet_subset_diff` |
| `MaximalUnrefinable.lean` | §3 (`L757-776`): Prop 4 characterization and counterexamples | `diff_subset_repairedWidehatUSet`, `maximalUnrefinableSet_diff_maxMissingUnrefinableSet_eq`, `maximalUnrefinableSet_diff_repairedWidehatUSet_subset`, `doubleTailPartition_even_counterexample`, `doubleTailPartition_three_counterexample`, `completePartition_counterexample`, `oddTailPartition_three_counterexample`, `not_maximalUnrefinableSet_diff_widehatUSet_subset` |
| `SemigroupCorrespondence.lean` | §3 (`L545-633, 724, 728`): Prop 3, Ex 8–10, Apéry vs. `\Vec{p}_λ`, Lemma 6 | `numericalSemigroupPartitionSet_ssubset_unrefinableSet`, `example19Partition`, `aperySet_le_forbiddenVector`, `hookLength_firstCol_partitionDiagram`, `hookLength_topRow_partitionDiagram`, `isUnrefinable_iff_hookLength_partitionDiagram` |
| `SymmetricCorrespondence.lean` | §3 (`L644-714`): Lemma 7 (`#NS(k) < #U(k)`), Lemmas 8–10 (–), Ex 11, Cors 2–3, Thm 1 | `ncard_numericalSemigroupsOfFrobenius_lt`, `mem_parts_iff_sub_mem_missingParts_of_isMaxMissing`, `exists_addSubmonoid_of_isMaxMissing_odd`, `maxMissingEquivSymmetricSemigroup`, `ncard_maxMissingUnrefinableOfLargestPart_eq_symmetric` |
| `MexDecomposition.lean` | §3 (`L716-743`): `U(L, m₁)` insertion, Ex 12, and Figure  | `unrefinableOfLargestPartMex`, `insert_mem_unrefinableOfLargestPartMex`, `reticoloBasePartition`, `ncard_unrefinableOfLargestPartMex_thirteen_three`, `reticolo_path_preserves_unrefinable` |

## Formalization Notes

Statement discrepancies and boundary conditions identified in `main.tex` (`arXiv:2601.10227v1`, Lorenzo Campioni, *Unrefinable Partitions into Distinct Parts and Numerical Semigroups*), together with compiling Lean 4 counterexamples and repaired statements in `namespace Papers.arxiv_2601_10227`.

1. **Definition of saturated forbidden vector (`main.tex:337-340`, )**:
   - **Discrepancy**: The prose defines $\Vec{p}_\lambda$ as saturated if all its entries are finite, whereas the displayed condition writes $\#\{p_j \le l \mid 0 \le j \le \mu_1 - 1\} = \mu_1$ (where $l$ is the length of $\lambda$).
   - **Counterexample**: For Example 1's unrefinable partition $\lambda = (1, 2, 3, 4, 5, 8, 10, 11, 12, 14, 17)$ of length $l = 11$ with $\mu_1 = 6$, all six entries of $\Vec{p}_\lambda = (24, 7, 20, 9, 16, 23)$ are finite, yet only two entries ($7$ and $9$) satisfy $p_j \le 11$.
   - **Lean verification**: `saturated_card_le_length_erratum` in `UnrefinableSequences.lean`; the finiteness characterization is formalized as `IsSaturatedForbiddenVector`.

2. **Converse of Lemma 3 (`main.tex:344-351`)**:
   - **Discrepancy**: After showing that $\gcd(\mu_1, \mu_i) = 1$ for some $\mu_i \in \mathcal{M}_\lambda$ implies saturation and finiteness (`lemma3_saturated_and_finite_of_coprime`), Lemma 3 asserts: *"Otherwise, the sequence may continue indefinitely, giving an infinite unrefinable sequence."* This converse fails when no single non-minimal missing part is coprime to $\mu_1$ yet $\gcd(\mathcal{M}_\lambda) = 1$.
   - **Counterexample**: The unrefinable partition $\lambda = (1, 2, 3, 4, 5, 7, 10, 11)$ has $\mu_1 = 6$ and $\mathcal{M}_\lambda = \{6, 8, 9\}$ (so $\gcd(6, 8) = 2 \ne 1$ and $\gcd(6, 9) = 3 \ne 1$), yet $\Vec{p}_\lambda = (24, 25, 8, 9, 22, 17)$ is saturated and every unrefinable extension of $\lambda$ is contained in $\{1, \dots, 25\}$ and is finite.
   - **Lean verification & sharp repair**: `lemma3_converse_counterexample`, `isSaturatedForbiddenVector_iff_setGcd_eq_one`, `isSaturatedForbiddenVector_iff_forall_extension_finite`, and `exists_infinite_unrefinableSet_of_one_lt_setGcd` in `UnrefinableSequences.lean` (saturation and finiteness of all unrefinable extensions hold if and only if `Nat.setGcd (missingParts p) = 1`).

3. **Minimal generating set in Example 4 (`main.tex:390-392`)**:
   - **Discrepancy**: For $S = \{0, 3, 6, 8, 9, 11, 12, 14, \to\} = \langle 3, 8 \rangle$, the text writes $\mathrm{msg}(S) = \{3, 8, 16\}$ and $e(S) = 3$. Since $16 = 8 + 8 \in \langle 3, 8 \rangle$, $16$ is redundant, so $\mathrm{msg}(S) = \{3, 8\}$ and $e(S) = 2$.
   - **Lean verification**: `sixteen_notMem_minimalGenerators_exampleSemigroup390`, `minimalGenerators_exampleSemigroup390`, and `embeddingDimension_exampleSemigroup390` in `NumericalSemigroups.lean`.

4. **Apéry set modulo `5` in Example 5 (`main.tex:406-412`)**:
   - **Discrepancy**: For $S = \{0, 3, 6, 8, 9, 11, 12, 14, \to\}$, the second bullet states $Ap(S, 5) = \{0, 6, 12, 8, 9\}$. Here $5 \notin S$ (whereas `main.tex:402-404` defines $Ap(S, n)$ for $n \in S \setminus \{0\}$), and the residue minima $\{\min\{s \in S \mid s \equiv i \pmod 5\} \mid 0 \le i < 5\}$ are $\{0, 6, 12, 3, 9\}$ (since $3 \in S$ and $3 < 8$ in class $3 \pmod 5$).
   - **Lean verification**: `five_notMem_exampleSemigroup390` and `residueMinima_exampleSemigroup390_five` in `NumericalSemigroups.lean`.

5. **Apéry set vs. vector of forbidden elements (`main.tex:555`, `main.tex:728`)**:
   - **Discrepancy**: `main.tex:555` asserts that for a numerical semigroup $S$ with multiplicity $s_1$ and gap partition $\lambda$, $Ap(S, s_1)$ coincides with $\Vec{p}_\lambda$ outside index $0$; and `main.tex:728` writes $\Vec{p}_\lambda = (6, 16, 8)$ for $\lambda = (1, 2, 4, 5, 7, 10, 13)$ (associated with $S = \langle 3, 8 \rangle$). In general, each nonzero-residue entry of $\Vec{p}_\lambda$ is only bounded below by the corresponding Apéry element, and entries of $\Vec{p}_\lambda$ can strictly exceed the Apéry element or remain $\infty$.
   - **Counterexamples**:
     - For $S = \langle 3, 8 \rangle$ ($\lambda = (1, 2, 4, 5, 7, 10, 13)$), $Ap(S, 3) = \{0, 16, 8\}$ while $\Vec{p}_\lambda = (6, 19, 8)$ ($16 \notin \mathcal{M}_\lambda$): `counterexample_apery_vs_forbidden_390` in `SemigroupCorrespondence.lean` and `forbiddenVector_reticoloBasePartition` in `MexDecomposition.lean`.
     - For $S = \langle 2, 5 \rangle$ ($\lambda = (1, 3)$), $Ap(S, 2) = \{0, 5\}$ while $\Vec{p}_\lambda = (\infty, \infty)$: `counterexample_forbidden_top` in `SemigroupCorrespondence.lean`.
   - **True general relation**: `aperySet_le_forbiddenVector` and `forbiddenVector_zero_eq_mul` in `SemigroupCorrespondence.lean`.

6. **Column range in Lemma  item 2 (`main.tex:585`)**:
   - **Discrepancy**: For $S_\lambda = \{0, s_1, \dots, s_n, \to\}$ ($n = \#\mathcal{M}_\lambda$), the Young diagram $Y_{S_\lambda}$ has $\#\mathcal{M}_\lambda + 1$ columns (as in `main.tex:422` and Example `main.tex:602-633`, which has $4$ columns for $\#\mathcal{M}_\lambda = 3$). Item 2 (`main.tex:585`) states the top-row hook-length formula $\lambda_t - \mu_{i-1}$ for $2 \le i \le \#\mathcal{M}_\lambda$, omitting the final column $i = \#\mathcal{M}_\lambda + 1$.
   - **Lean verification**: `hookLength_topRow_partitionDiagram` (valid for all $1 \le j \le \#\mathcal{M}_\lambda$, i.e., columns $2 \le i \le \#\mathcal{M}_\lambda + 1$) and `hookLengths_diagram_example19Partition` in `SemigroupCorrespondence.lean`.

7. **Boundary cases `k = 1, 2` for `#NS(k) < #\mathcal{U}(k)` (`main.tex:646-651`)**:
   - **Discrepancy**: The lemma states $\#NS(k) < \#\mathcal{U}(k)$ without lower bound on $k$.
     - At $k = 1$, $NS(1) = \{\langle 2, 3 \rangle\}$ and $\mathcal{U}(1) = \{(1)\}$, so $\#NS(1) = 1 = \#\mathcal{U}(1)$ (and with the convention $t \ge 2$ parts from `main.tex:83`, $\#\{\lambda \in \mathcal{U}(1) \mid \mathrm{len}(\lambda) \ge 2\} = 0$).
     - At $k = 2$, $NS(2) = \{\langle 3, 4, 5 \rangle\}$ has cardinality $1$, while $\mathcal{U}(2) = \{(2), (1, 2)\}$ has cardinality $2 > 1$ if one-part partitions are admitted, but cardinality $1 = \#NS(2)$ when restricting to partitions with at least two parts.
   - **Lean verification & repaired bound**: `counterexample_ns_lt_u_one`, `counterexample_ns_lt_u_two_ge_two`, `ncard_numericalSemigroupsOfFrobenius_two`, `ncard_numericalSemigroupsOfFrobenius_lt` (`k ≥ 3`), and `ncard_numericalSemigroupsOfFrobenius_lt_two_parts` (`k ≥ 3`) in `SymmetricCorrespondence.lean`.

8. **Initial coordinate `(\Vec{p}_\lambda)_1 = 2\mu_1` on `\bar{\mathcal{U}}(\lambda_t)` with prime `\lambda_t` (`main.tex:724`)**:
   - **Discrepancy**: `main.tex:724` writes that for $\lambda \in \bar{\mathcal{U}}(\lambda_t)$ with $\lambda_t$ prime, $S_\lambda \in NS$ and $(\Vec{p}_\lambda)_1 = 2\mu_1$ (the $0$-residue coordinate). Beyond the excluded case $\lambda_t = 3$ noted in `main.tex:699-701` (`remarkThreePartition_not_semigroup`), the equality $(\Vec{p}_\lambda)_0 = 2\mu_1$ fails in general for prime $\lambda_t > 3$.
   - **Counterexample**: For $S = \langle 4, 5, 6 \rangle$, $\lambda = (1, 2, 3, 7)$ has prime $\lambda_t = 7$, $\#\mathcal{M}_\lambda = 3 = \lfloor 7 / 2 \rfloor$, and $\mu_1 = 4$, yet $\Vec{p}_\lambda = (16, 5, 6, 11)$, so the $0$-residue coordinate is $16 \ne 8 = 2 \cdot 4$.
   - **Lean verification**: `counterexample_forbidden0_not_two_mul` in `SemigroupCorrespondence.lean`.

9. **Insertion criterion and single-coordinate update (`main.tex:724-725`)**:
   - **Discrepancy**: Starting from $\lambda \in \bar{\mathcal{U}}(\lambda_t)$ with $\lambda_t$ prime and continuing iteratively along $\lambda^* \in \mathcal{U}(\lambda_t, \mu_1)$, `main.tex:725` claims two properties when inserting $w = (\Vec{p}_\lambda)_i$:
     1. *Sufficiency of distinct-coordinate sums*: if $(\Vec{p}_\lambda)_i \ne (\Vec{p}_\lambda)_j + (\Vec{p}_\lambda)_k$ for all $j < k$ distinct from $i$, then $\lambda \cup \{(\Vec{p}_\lambda)_i\} \in \mathcal{U}(\lambda_t, \mu_1)$.
        - Without the omitted $w < \lambda_t$ guard, this fails directly on $\lambda = (1, 2, 4, 5, 7, 10, 13) \in \bar{\mathcal{U}}(13, 3)$ ($13$ prime, $\Vec{p}_\lambda = (6, 19, 8)$): $w = 19 = (\Vec{p}_\lambda)_1$ is not $(\Vec{p}_\lambda)_j + (\Vec{p}_\lambda)_k$ for $j \ne k$ distinct from $1$ ($6 + 8 = 14 \ne 19$), yet $\lambda \cup \{19\}$ leaves $\mathcal{U}(13, 3)$ (largest part $19 \ne 13$) and refines via $8 + 11 = 19$ (`counterexample_insertion_unbounded_refinable`).
        - Even with $w < \lambda_t$ and prime $\lambda_t$, along the iterated $\mathcal{U}(\lambda_t, \mu_1)$ procedure starting from $\lambda_0 = (1, 2, 3, 4, 7, 8, 9, 13, 14, 19) \in \bar{\mathcal{U}}(19, 5)$ ($19$ prime, $\Vec{p}_{\lambda_0} = (10, 6, 12, 18, 24)$), one valid insertion of $12 = (\Vec{p}_{\lambda_0})_2 < 19$ produces $\lambda_1 = (1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 19) \in \mathcal{U}(19, 5)$ with $\Vec{p}_{\lambda_1} = (10, 6, 17, 18, 24)$. Here $w = 17 < 19$ is not $(\Vec{p}_{\lambda_1})_j + (\Vec{p}_{\lambda_1})_k$ for any $j \ne k$, yet $\lambda_1 \cup \{17\}$ is refinable via $6 + 11 = 17$ (`counterexample_insertion_same_residue_refinable`).
     2. *Single-coordinate update*: inserting $(\Vec{p}_\lambda)_i$ changes $\Vec{p}_\lambda$ only at index $i$, to $(\Vec{p}_\lambda)_i + \mu_1$. Counterexample directly on $\lambda = (1, 2, 4, 5, 7, 10, 13) \in \bar{\mathcal{U}}(13, 3)$ ($13$ prime): inserting $w = 8 = (\Vec{p}_\lambda)_2 < 13$ yields $\lambda^* = (1, 2, 4, 5, 7, 8, 10, 13) \in \mathcal{U}(13, 3)$, changing $\Vec{p}$ from $(6, 19, 8)$ to $(6, 25, 11)$ at both index $2$ and index $1$ (`counterexample_insertion_updates_other_coord`).
   - **Lean verification & sharp repair**: `insert_mem_unrefinableOfLargestPartMex` and `insert_forbiddenVector_mem_unrefinableOfLargestPartMex` in `MexDecomposition.lean` (requiring $w < \lambda_t$, $w \ne \mu_1$, and $w \ne a + b$ for all distinct $a < b \in \mathcal{M}_\lambda \setminus \{w\}$).

10. **Omitted families in `\widehat{\mathcal{U}}` (Proposition 4, `main.tex:757-769`)**:
    - **Discrepancy**: Proposition 4 defines $\widehat{\mathcal{U}} = \{(1, \dots, 2k-3, 4k-6) \mid k \ge 4\} \cup \{(1, \dots, 2k-2, 4k-5) \mid k \ge 4\} \cup \{\widetilde{\pi}_n \mid n \ge 6\}$ and claims $(\widetilde{\mathcal{U}} \setminus \widehat{\mathcal{U}}) \subseteq \bar{\mathcal{U}}$. This omits:
      - the infinite even-parameter family $(1, \dots, 2k-2, 4k-4)$ of weight $T_{2k, 3}$ ($k \ge 2$, including $(1, 2, 4)$ at $k = 2$, $N = 7$) from the second part of `[ACC, Proposition 2.9]`;
      - small-weight maximal unrefinable partitions $\pi_n$ ($2 \le n \le 5$), $(1, 2, 3, 6)$ ($N = 12$), and $(1, 2, 3, 4, 7)$ ($N = 17$, the $k = 3$ case of $(1, \dots, 2k-2, 4k-5)$).
      (Additionally, `main.tex:774` writes $\eta = (1, n-2, 2n-5)$ instead of $(1, \dots, n-2, 2n-5)$.)
    - **Counterexamples**: `doubleTailPartition_even_counterexample` ($k \ge 2$), `doubleTailPartition_three_counterexample`, `not_maximalUnrefinableSet_diff_widehatUSet_subset`, `completePartition_counterexample`, and `oddTailPartition_three_counterexample` in `MaximalUnrefinable.lean`.
    - **Lean exact characterization**: `repairedWidehatUSet` in `MaximalPartitionFamilies.lean`, together with `maximalUnrefinableSet_diff_maxMissingUnrefinableSet_eq` ($\widetilde{\mathcal{U}} \setminus \bar{\mathcal{U}} = \widehat{\mathcal{U}}_{\mathrm{rep}}$) and `maximalUnrefinableSet_diff_repairedWidehatUSet_subset` ($(\widetilde{\mathcal{U}} \setminus \widehat{\mathcal{U}}_{\mathrm{rep}}) \subseteq \bar{\mathcal{U}}$) in `MaximalUnrefinable.lean`.
