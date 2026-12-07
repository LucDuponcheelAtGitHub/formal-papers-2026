# Posets of Hyper $(b, t)$-ary Partitions are Distributive Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of Elsa Selin Frankel, *Posets of Hyper $(b,t)$-ary Partitions are Distributive Lattices* (`arXiv:2609.19326`).

## Formalization Notes

### 1. Covering Condition in Single-Part Refinement Uniqueness (Section 3, Lemma 3.3)

- **Source location**: `main.tex`, lines 287–293 (`arXiv:2609.19326`, Section 3, Lemma 3.3).
- **Note**: Lemma 3.3 states that for a hyper $(b, t)$-ary partition $\lambda \in \mathcal{H}_{b,t}(n)$ and a part $\lambda_i$ of $\lambda$, either $\lambda_i$ can be refined to obtain a unique hyper $(b, t)$-ary partition $\mu \in \mathcal{H}_{b,t}(n)$, or $\lambda_i$ cannot be refined to obtain a hyper $(b, t)$-ary partition at all. Under the general refinement relation of Definition 3.1 (`main.tex`, lines 243–245), replacing a single part $\lambda_i = b^k$ with $k \ge 2$ by a sum of powers of $b$ need not be a single elementary $b^k \mapsto b \cdot b^{k-1}$ step: in the hyperbinary case $b = 2, t = 2, n = 4$, the partition $\lambda = \{4\} \in \mathcal{H}_{2,2}(4)$ has single part $\lambda_1 = 4$, which refines to both $\mu_1 = \{2, 2\} \in \mathcal{H}_{2,2}(4)$ ($4 = 2 + 2$) and $\mu_2 = \{2, 1, 1\} \in \mathcal{H}_{2,2}(4)$ ($4 = 2 + 1 + 1$), with $\mu_1 \neq \mu_2$ (and when $t \ge b^2$, e.g. $b = 2, t = 4, n = 4$, also homogeneously to $\{1, 1, 1, 1\}$). All downstream arguments in Section 3 (Lemma 3.5, Theorem 3.7, Theorem 3.10, and Remark 3.11) invoke Lemma 3.3 specifically for *covering* refinements $\lambda \lessdot \mu$ in $\mathcal{H}_{b,t}(n)$, where every cover is an elementary $1 \to b$ split $b^k \mapsto b \cdot b^{k-1}$ and the uniqueness dichotomy holds verbatim.
- **Lean counterexample & amended theorem** (`Papers/arxiv_2609_19326/RefinementPoset.lean`):
  - Counterexample to unrestricted single-part refinement uniqueness on $\mathcal{H}_{2,2}(4)$ (`b = 2`, `t = 2`, `n = 4`): `Papers.arxiv_2609_19326.exists_two_singlePartRefinements_hyperbinary_four`.
  - Sharp covering-refinement uniqueness dichotomy (`2 ≤ b`, `b ≤ t`): `Papers.arxiv_2609_19326.existsUnique_covBy_singlePartRefinementAt_or_not_exists` and `Papers.arxiv_2609_19326.exists_covBy_singlePartRefinementAt_iff`.

## Source & Attribution

- **Title**: *Posets of Hyper $(b,t)$-ary Partitions are Distributive Lattices*
- **Author(s)**: Elsa Selin Frankel (Elsa Frankel)
- **Copyright**: Copyright © 2026 Elsa Frankel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19326 (`arXiv:2609.19326v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, theorem, remark, and Hasse-diagram construction in Sections 2 and 3 of `arXiv:2609.19326` is formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2609_19326`:

1. **General Lattice Criteria (`Papers/arxiv_2609_19326/LatticeCriteria.lean`)**:
   - **Section 2, Figure 1 & Theorems 2.1–2.2 (Grätzer)**: Exact covering (`CovBy`) and cardinality properties of the five-element diamond lattice `DiamondM3` ($M_3$) and pentagon lattice `PentagonN5` ($N_5$), equivalence of the modular law and of the dual distributive laws, and Grätzer's forbidden-sublattice characterizations `gratzer_isDistribLattice_iff` and `gratzer_isModularLattice_iff`.
   - **Section 3, Theorem 3.6 (Björner–Edelman–Ziegler, 1990)**: Local cover-join lattice criterion `bjornerEdelmanZieglerLattice` (with finite and finite-Krull-dimension specializations `bjornerEdelmanZieglerLatticeOfFinite` and `bjornerEdelmanZieglerLatticeOfKrullDimNeTop`) constructing a compatible `Lattice` on any bounded poset with ascending and descending chain conditions where every pair of covers of a common element admits a join.
   - **Section 3, Propositions 3.8–3.9 (Stanley)**: Equivalence on finite lattices between existence of a submodular `ℕ`-grading $\rho(x \land y) + \rho(x \lor y) \le \rho(x) + \rho(y)$ and the weak upper-semimodular covering law (`stanley_graded_semimodular_iff`), together with the rank-additivity characterization of finite modular graded lattices (`stanley_modular_iff_grade_add`).

2. **Refinement Posets & Grading of $\mathcal{H}_{b,t}(n)$ (`Papers/arxiv_2609_19326/RefinementPoset.lean`)**:
   - **Section 2 & Section 3, Definition 3.1 & Figure 2**: Integer partition refinement order `Refines` on `Nat.Partition n` (with composition surjection `ofComposition_surjective`), bounded poset `PartitionPoset n`, and complete verification of the seven-element Hasse diagram of `PartitionPoset 5` ($\overline{\mathcal{H}(5)}$) witnessing failure of the lattice property (`not_exists_isLUB_part41_part32`, `not_exists_lattice_partitionPoset_five`).
   - **Section 3, Definition 3.2**: Hyper $(b, t)$-ary partitions `IsHyperPartition` and induced refinement poset `HyperPartition b t n`, cumulative $b$-ary split coordinates `splitCount` (`le_iff_forall_splitCount_le`, `ofSplitCount`), and elementary $b$-ary split characterization of covers (`covBy_iff_exists_elementarySplit`).
   - **Section 3, Lemma 3.3**: Formalization note counterexample (`exists_two_singlePartRefinements_hyperbinary_four` on $\mathcal{H}_{2,2}(4)$) and sharp covering-refinement uniqueness dichotomy (`existsUnique_covBy_singlePartRefinementAt_or_not_exists`); see `## Formalization Notes`.
   - **Section 3, Lemmas 3.4–3.5**: Base-$b$ minimum `baseRepr` ($\hat{0}$) and maximum `longestHyperPartition` ($\hat{1}$) for $2 \le b \le t$ (`HyperPartition.instBoundedOrder`, with boundary emptiness witness `isEmpty_hyperPartition_one_one_two` at $b = 1$), unique longest partition (`existsUnique_longest_hyperPartition`), rank formula $\ell(\lambda) = (b - 1)\rho(\lambda) + \ell(\hat{0})$ (`card_parts_eq_mul_rank_add_baseRepr`), and `GradeOrder ℕ`, `GradeMinOrder ℕ`, and `GradeBoundedOrder` instances of finite rank (`krullDim_hyperPartition_lt_top`).

3. **Distributive Lattice Structure & Boolean Intervals (`Papers/arxiv_2609_19326/DistributiveLattice.lean`)**:
   - **Section 3, Lemma 3.4**: Sharp uniqueness of both the part-count maximizer (`existsUnique_max_card_parts_hyperPartition`) and the maximal element (`existsUnique_isMax_hyperPartition`) in `HyperPartition b t n` for $2 \le b \le t$.
   - **Section 3, Theorem 3.7 & Figure 3**: Local diamond cover-join property (`exists_isLUB_and_covBy_of_covBy_covBy`), lattice construction `hyperPartitionLatticeOfBEZ` via the Björner–Edelman–Ziegler criterion, computable `Lattice (HyperPartition b t n)` instance (`HyperPartition.instLattice`, equal to `hyperPartitionLatticeOfBEZ` for $2 \le b \le t$), and coordinate join/meet formulas (`splitCount_sup`, `splitCount_inf`).
   - **Section 3, Theorem 3.10**: Lower and upper covering laws (`covBy_sup_of_inf_covBy_hyperPartition`, `inf_covBy_of_covBy_sup_hyperPartition`), modularity via Stanley's rank criteria (`rank_add_rank_eq_rank_inf_add_rank_sup`, `hyperPartition_isModularLattice`), $N_5$- and $M_3$-avoidance (`hyperPartition_no_pentagonN5`, `not_covBy_sup_of_three_covBy`, `hyperPartition_no_diamondM3`), and distributive lattice structure via Grätzer's theorem (`hyperPartition_isDistribLattice`, `hyperPartition_isDistribLattice_all`, `HyperPartition.instDistribLattice`).
   - **Section 3, Figure 4 & Remark 3.11**: Explicit order isomorphism `iccThreeCoversOrderIsoFinsetFinThree` between `[λ, μ₀ ⊔ μ₁ ⊔ μ₂]` and the Boolean lattice `Finset (Fin 3)` ($B_3$, cardinality `8` via `card_icc_threeCovers`) whenever `μ₀, μ₁, μ₂` are three pairwise distinct covers of `λ`, together with concrete witnesses on $\mathcal{H}_{2,2}(6)$, $\mathcal{H}_{2,2}(10)$, $\mathcal{H}_{2,2}(42)$, and $\mathcal{H}_{3,4}(12)$.
