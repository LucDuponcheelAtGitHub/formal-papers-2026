# A Note on Ordinal Submodularity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> Satoru Fujishige and Ryuhei Mizutani, *A Note on Ordinal Submodularity*, `arXiv:2602.16203v1` (2026-02-18), https://arxiv.org/abs/2602.16203.

Every definition, lemma, theorem, remark, hierarchy relationship in Figure 1, and structural characterization in Sections 1–4 of the compiled LaTeX source (`note02-27a.tex`, `arXiv:2602.16203v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *A Note on Ordinal Submodularity*
- **Author(s)**: Satoru Fujishige (Research Institute for Mathematical Sciences, Kyoto University) and Ryuhei Mizutani (Faculty of Science and Technology, Keio University)
- **Copyright**: Copyright © 2026 Satoru Fujishige, Ryuhei Mizutani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16203 (`arXiv:2602.16203v1`, submitted 2026-02-18); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2602.16203.lean` and `Papers/arxiv-2602.16203/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

For a finite ground set $E$ and a totally ordered codomain $(\mathbb{P}, \le)$ (and more generally on arbitrary lattices $L$, including the integer vector lattice $\mathbb{Z}^E$ discussed in Section 1), the paper studies ordinal notions of submodularity for functions $f : 2^E \to \mathbb{P}$ and characterizes their global minimizers:

- **(Q1)**: $f(X) \le f(X \cap Y) \implies f(X \cup Y) \le f(Y)$
- **(Q2)**: $f(X) < f(X \cap Y) \implies f(X \cup Y) < f(Y)$
- **(Q3)**: $f(X) < f(X \cap Y) \implies f(X \cup Y) \le f(Y)$
- **(Q4)**: $\min\{f(X \cup Y), f(X \cap Y)\} \le \max\{f(X), f(Y)\}$
- **Quasisubmodularity**: both **(Q1)** and **(Q2)** hold for all $X, Y$
- **(Qh)**: $f(X) = f(Y) \implies \bigl(f(X \cup Y) = f(X \cap Y) = f(X)\bigr) \lor \bigl(f(X \cup Y) < f(X)\bigr) \lor \bigl(f(X \cap Y) < f(X)\bigr)$

All definitions and theorems are formulated inside `namespace Papers.arxiv_2602_16203` on general `Lattice` carriers and specialized explicitly to finite Boolean lattices `Finset E` and coordinatewise integer vector lattices `E → ℤ`:

1. **Ordinal Submodularity Classes, Dualities, and Hierarchy** (`OrdinalSubmodular.lean`):
   - Defines `IsQ1Submodular`, `IsQ2Submodular`, `IsQ3Submodular`, `IsQ4Submodular`, `IsQuasisubmodular`, and `IsWeaklyQuasisubmodular`, together with disjunctive and symmetric characterizations, invariance under lattice homomorphisms and strictly monotone codomain maps, and specializations to `Finset E` and `E → ℤ`.
   - Formalizes codomain order-duality with ordinal supermodularity (`IsQ1Supermodular`–`IsQuasisupermodular`), domain lattice duality (`Lᵒᵈ`) and Boolean complementation (`(·ᶜ)`), self-duality of `(Q3)`, `(Q4)`, quasisubmodularity, and ordinary submodularity (`TauCeti.IsSubmodular`), and the exact duality between `(Q1)` and `(Q2)` (Remark 1).
   - Proves the implication chain from ordinary submodularity to quasisubmodularity, `(Q1)`/`(Q2)`, `(Q3)`, and `(Q4)` (Remark 2 and Lemma 2.1), the pointwise union characterization `isQ3Submodular_iff_forall_q1_or_q2`, the Remark 3 strict-chain criterion, and explicit set functions on `Finset (Fin 2)` witnessing every inclusion and strict separation in the Section 2 hierarchy (`figure1_hierarchy_and_strict_separations`). Note: the external EPS graphic `Fig1.eps` referenced at `note02-27a.tex:218` is not present in the staged arXiv source archive, and the diagram's mathematical content is completely determined by Section 2 and Remarks 1–3.

2. **Local-to-Global Characterizations of Minimizers** (`Minimizers.lean`):
   - Models order intervals $[X, Y] = \{Z \in 2^E \mid X \subseteq Z \subseteq Y\}$ via `Set.Icc X Y` and global minimizer sets $\mathcal{D}_f = \mathrm{Arg}\min\{f(X) \mid X \in 2^E\}$ via `minimizerSet f = {X | IsMinOn f Set.univ X}`.
   - Proves Lemma 3.1 (`IsQ1Submodular.exists_isMinOn_univ_mem_Icc_univ`) and Theorem 3.2 (`IsQ1Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union`), together with general-lattice versions assuming `(minimizerSet f).Nonempty` (`*_of_nonempty`, applying directly to the infinite integer vector lattice `E → ℤ` of Section 1): for any `(Q1)`-submodular function, a minimizer $X^*$ over $[\emptyset, X^*] \cup [X^*, E]$ (or `Set.Iic x^* ∪ Set.Ici x^*`) is a global minimizer.
   - Derives the corresponding local-to-global characterizations for quasisubmodular and ordinary submodular functions (Remark 4), proves that $\mathcal{D}_f$ is join-closed under `(Q1)`, meet-closed under `(Q2)`, and a sublattice (`IsSublattice`) under quasisubmodularity (Remark 5), and proves the dual `(Q2)`-submodular interval and local-to-global theorems (Remark 6).
   - Formalizes Condition `(*)` as `Function.Injective f` (together with its induced linear order `inducedLinearOrder` and uniqueness of the global minimizer), proves Theorem 3.3 (`IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_finset_Icc_union` and its general-lattice `_of_nonempty` version), and establishes non-vacuity and sharpness witnesses on `Finset (Fin 2)` and `Fin 2 → ℤ` (`q1NotInfClosedFn_theorem32_witness`, `q2NotSupClosedFn_remark6_witness`, `strictQ4WitnessFinTwo_section32_witness`, `intVecAbsSum_section1_witness`, `q3LocalNotGlobalFn`, `q4NonInjLocalNotGlobalFn`).

3. **`(Qh)`-Submodularity and $k$-Hierarchical Lattices** (`Hierarchical.lean`):
   - Defines `IsQhSubmodular` and proves `IsQuasisubmodular.isQhSubmodular` and `IsQhSubmodular.of_isSubmodular`, along with lattice-homomorphism, strict-monotone, and order-dual / Boolean-complement invariances.
   - Constructs the strictly increasing distinct value sequence $\mu_1 < \mu_2 < \dots < \mu_p$ (`sortedValue`) and the strictly nested sublevel chain $\emptyset = \mathcal{F}_0 \subset \mathcal{F}_1 \subset \dots \subset \mathcal{F}_p = 2^E$ (`sublevelFamily`, `sublevelFamily_strictMonoOn`) of Equation (4.1).
   - Defines $k$-hierarchical lattices (`IsKHierarchicalLattice`, together with the equivalent pairwise-disjoint level-partition formulation `IsHierarchicalLevelPartition` and the $k = 1$ nonempty sublattice equivalence `isKHierarchicalLattice_one_iff`) and proves both directions of the equivalence with $k$-th sublevel families $\mathcal{F}_k$ of `(Qh)`-submodular functions (`IsQhSubmodular.isKHierarchicalLattice_sublevelFamily` and `isKHierarchicalLattice_iff_exists_sublevelFamily` via `hierarchicalRankFn`).

4. **Separation Witnesses and Constrained Complement Minimization** (`ConstrainedMinimization.lean`):
   - Constructs explicit non-injective (`Finset (Fin 3)`) and injective (`Finset (Fin 2)`) witnesses separating `(Qh)` from `(Q1)`–`(Q4)` and quasisubmodularity (`figure_qh_independence`).
   - Formalizes the constrained minimization problem $\min\{\varphi(X) \mid f(X) > \mu_k\}$ of Equation (4.2), proving feasible-set nonemptiness and attainment for $1 \le k < p$, preservation of `(Q1)`, `(Q2)`, quasisubmodularity, and ordinary submodularity under restriction to sublattices, ordinal uncrossing bounds, the Birkhoff-type decomposition of the complement of any $1$-hierarchical lattice into principal sublattices (`finset_compl_sublattice_eq_union_principal_sublattices`), and the explicit `k = 1` minimization reduction (`isMinOn_compl_sublattice_iff_forall_principal_sublattices`, `problem42_one_reduces_to_principal_sublattices`).
   - Verifies a concrete benchmark (`isQhSubmodular_benchmarkQhFinTwo`, `isSubmodular_benchmarkObjFinTwo`, `benchmarkFinTwo_problem42`) on `Finset (Fin 2)`.

## Section-to-Module Mapping

| Paper section (`arXiv:2602.16203v1`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Lattice & $\mathbb{Z}^E$ formulation | `Papers/arxiv-2602.16203/OrdinalSubmodular.lean`, `Papers/arxiv-2602.16203/Minimizers.lean` | `pi_sup_apply`, `pi_inf_apply`, `indicatorLatticeHom`, `intVecMax`, `intVecQuasiNonSubmod`, `intVecAbsSum_section1_witness` |
| Section 2 | **(Q1)**–**(Q4)**, quasisubmodularity, Remarks 1–3, Figure 1, Lemma 2.1 | `Papers/arxiv-2602.16203/OrdinalSubmodular.lean` | `IsQ1Submodular`–`IsQ4Submodular`, `IsQuasisubmodular`, `IsWeaklyQuasisubmodular`, `isQ3Submodular_iff_forall_q1_or_q2`, `IsQ3Submodular.isQ4Submodular`, `strictQ4WitnessFinTwo`, `figure1_hierarchy_and_strict_separations` |
| Section 3.1 | Intervals $[X, Y]$, Lemma 3.1, Theorem 3.2, Remarks 4–6 | `Papers/arxiv-2602.16203/Minimizers.lean` | `minimizerSet`, `IsQ1Submodular.exists_isMinOn_univ_mem_Ici_of_nonempty`, `IsQ1Submodular.exists_isMinOn_univ_mem_Icc_univ`, `IsQ1Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union`, `IsQuasisubmodular.isSublattice_minimizerSet`, `IsQ2Submodular.isMinOn_univ_of_isMinOn_finset_Icc_union` |
| Section 3.2 | Condition `(*)`, Theorem 3.3, sharpness witnesses | `Papers/arxiv-2602.16203/Minimizers.lean` | `inducedLinearOrder`, `IsQ4Submodular.isMinOn_univ_of_injective_of_isMinOn_finset_Icc_union`, `strictQ4WitnessFinTwo_section32_witness`, `q3LocalNotGlobalFn`, `q4NonInjLocalNotGlobalFn` |
| Section 4 | **(Qh)**-submodularity, chain `(4.1)`, $k$-hierarchical lattices | `Papers/arxiv-2602.16203/Hierarchical.lean` | `IsQhSubmodular`, `IsQuasisubmodular.isQhSubmodular`, `sortedValue`, `sublevelFamily`, `IsKHierarchicalLattice`, `isKHierarchicalLattice_iff_exists_sublevelFamily` |
| Section 4 | **(Qh)** separations, problem `(4.2)`, principal-sublattice reduction, benchmark | `Papers/arxiv-2602.16203/ConstrainedMinimization.lean` | `figure_qh_independence`, `problem42_exists_isMinOn`, `finset_compl_sublattice_eq_union_principal_sublattices`, `problem42_one_reduces_to_principal_sublattices`, `isSubmodular_benchmarkObjFinTwo`, `benchmarkFinTwo_problem42` |

## Verification

From the repository root, build and verify the umbrella module and its axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2602_16203'
```
