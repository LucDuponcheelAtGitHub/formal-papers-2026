# Complexity of Extensions of Non-Archimedean CLI Polish Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the paper `arXiv:2605.24379v1` (`manuV1.tex`).

## Source & Attribution

- **Title**: *On the complexity of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant metric*
- **Author(s)**: Longyun Ding, Xu Wang
- **Copyright**: Copyright © 2026 Longyun Ding, Xu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24379 (`arXiv:2605.24379v1`, matching `arXiv:2605.24379`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All definitions, propositions, lemmas, theorems, corollaries, and examples compiled in `manuV1.tex` (Sections 1–7) are formalized inside `namespace Papers.arxiv_2605_24379`, including self-contained proofs of the Section 2 background facts from Ding–Wang (2024) and Allison–Panagiotopoulos (2024) as well as a self-contained transfinite construction of proper $\alpha$-CLI closed subgroups of $\mathrm{Sym}(\mathbb{N})$ for every countable ordinal $\alpha < \omega_1$ in `CountableExtension.lean`.
- **Errata**: Two minor statement discrepancies in the compiled source text (`manuV1.tex` line 417 and line 2030) are documented with repaired formulations and genuine-carrier counterexamples in [Formalization Notes](#formalization-notes); every downstream theorem holds unconditionally under standard Lean axioms using the repaired definitions.

## Module Map

| Module | Source Scope | Highlights |
| :--- | :--- | :--- |
| [`RankPrelims.lean`](Papers/arxiv_2605_24379/RankPrelims.lean) | §2 preliminaries | $\omega(\alpha)$ (`omegaPart`), equivalence homomorphisms/reductions, `relRank` |
| [`TreeRank.lean`](Papers/arxiv_2605_24379/TreeRank.lean) | §2, §4.1 (Prop 2.1, 2.2, Lem 4.2) | Upward trees, `treeNodeRank`, `treeRank`, downward-closed additive bound |
| [`OrbitTree.lean`](Papers/arxiv_2605_24379/OrbitTree.lean) | §2 (Prop 2.3) | `OrbitTree`, `OrbitTreePlus`, Lipschitz/embedding transfer |
| [`PolishGroupFoundations.lean`](Papers/arxiv_2605_24379/PolishGroupFoundations.lean) | §2 (Prop 2.7, Becker–Kechris) | `IsDGNB`, `IsCLIGroup`, `IsTSIGroup`, `nhdsRank`, `groupRk`, `IsBalancedGroup` |
| [`GroupOrbitTree.lean`](Papers/arxiv_2605_24379/GroupOrbitTree.lean) | §2 (Thms 2.4, 2.5) | `CanonCosetSpace`, `dgnbRank`, basis invariance, CLI $\iff$ well-founded orbit tree |
| [`CLIHierarchy.lean`](Papers/arxiv_2605_24379/CLIHierarchy.lean) | §2 | `cliRank`, `IsAlphaCLI`, `IsLAlphaCLI`, `IsProperAlphaCLI`, `IsProperLAlphaCLI` |
| [`LowRankCharacterization.lean`](Papers/arxiv_2605_24379/LowRankCharacterization.lean) | §2 (Thm 2.6 (1)–(3)) | $0$-CLI $\iff$ trivial, $\mathrm{L}$-$0$-CLI $\iff$ countable discrete, $1$-CLI $\iff$ TSI |
| [`HierarchyPermanence.lean`](Papers/arxiv_2605_24379/HierarchyPermanence.lean) | §2 (Thm 2.6 (4)–(5), products) | Local $\alpha$-CLI, closed subgroups, quotients, binary and countable products |
| [`BalancedEquivalence.lean`](Papers/arxiv_2605_24379/BalancedEquivalence.lean) | §3, Thm 1.1, Probs 1–2 | `isAlphaCLI_iff_isBalancedGroup_one_add`, `DingWangProblem`, Errata #1 `errata1Subgroup` |
| [`RowFiniteEndomorphisms.lean`](Papers/arxiv_2605_24379/RowFiniteEndomorphisms.lean) | §4.2, §7 (Lems 7.1, 7.2) | `TopologicalAddEndZOmega`, matrix entries, compact-open basis, `maxRowSupportBound` |
| [`SemidirectPositive.lean`](Papers/arxiv_2605_24379/SemidirectPositive.lean) | §4.1 (Prop 4.1, Thms 4.3, 4.4) | Product `IsDGNB`, semidirect $(\beta + \alpha)$-CLI bound, wreath product bound |
| [`AutZOmegaSemidirect.lean`](Papers/arxiv_2605_24379/AutZOmegaSemidirect.lean) | §4.2 (Props 4.5, 4.6, Thm 4.7) | `TopologicalAddAutZOmega`, compact-open group topology, $(1 + \alpha)$-CLI bound |
| [`CountableExtension.lean`](Papers/arxiv_2605_24379/CountableExtension.lean) | §5, Thm 1.2, Ex 5.2 | `isProperLAlphaCLI_semidirectProduct_countable`, proper $\alpha$-CLI ($\alpha < \omega_1$), Ex 5.2 |
| [`ExtensionQuotientSetup.lean`](Papers/arxiv_2605_24379/ExtensionQuotientSetup.lean) | §6 (Props 6.1–6.2, Def 6.3, Lems 6.4–6.5) | Open-subgroup quotient isomorphism, `OrbitQuotient`, `stabilizerQuotientIndex`, `qSeq` |
| [`ExtensionUpperBound.lean`](Papers/arxiv_2605_24379/ExtensionUpperBound.lean) | §6, Thm 1.4 (Def 6.6, Lems 6.7–6.10, Thm 6.11) | Base tree $T_B$, lexicographic order, `isAlphaCLI_extension_upperBound` |
| [`UnitriangularCounterexample.lean`](Papers/arxiv_2605_24379/UnitriangularCounterexample.lean) | §7, Thm 1.3 (Prop 7.3, Lems 7.4–7.6) | `Unitriangular4`, proper $3$-CLI, abelian-by-abelian refutation, Errata #2 |

## Key Formalized Results

- **Equivalence of hierarchies (Theorem 1.1 / Theorem 3.9)**:
  `Papers.arxiv_2605_24379.isAlphaCLI_iff_isBalancedGroup_one_add` — for any non-archimedean Polish group $G$ and $\alpha < \omega_1$, `IsAlphaCLI G α ↔ IsBalancedGroup G (1 + α)`, together with `allisonPanagiotopoulosProblem_imp_dingWangProblem`.
- **Positive semidirect and wreath product bounds (Theorems 4.3, 4.4, 4.7)**:
  `Papers.arxiv_2605_24379.isAlphaCLI_semidirectProduct`, `Papers.arxiv_2605_24379.isAlphaCLI_permSubgroupWreathProduct_permSubgroup`, and `Papers.arxiv_2605_24379.isAlphaCLI_semidirectProduct_autZOmega`.
- **Countable-group semidirect extension counterexamples (Theorem 1.2 / Theorem 5.1 & Example 5.2)**:
  `Papers.arxiv_2605_24379.isProperLAlphaCLI_semidirectProduct_countable`, `Papers.arxiv_2605_24379.exists_properAlphaCLI_closedSubgroup_permNat`, `Papers.arxiv_2605_24379.exists_properLAlphaCLI_not_alphaCLI_countable_extension`, and `Papers.arxiv_2605_24379.not_dingWangProblem_of_countable_extension`.
- **Abelian-by-abelian proper $3$-CLI counterexample (Theorem 1.3 / Theorem 5.3)**:
  `Papers.arxiv_2605_24379.exists_proper_three_cli_abelian_extension`, `Papers.arxiv_2605_24379.not_dingWangProblem`, `Papers.arxiv_2605_24379.not_allisonPanagiotopoulosProblem`, and `Papers.arxiv_2605_24379.not_cliRank_subadditive_unitriangular4`.
- **General extension upper bound (Theorem 1.4 / Theorem 6.11)**:
  `Papers.arxiv_2605_24379.isAlphaCLI_extension_upperBound` — for a non-archimedean Polish group $G$ and proper closed normal subgroup $N \triangleleft G$, if `IsAlphaCLI N α` and `IsAlphaCLI (G ⧸ N) β`, then `IsAlphaCLI G (β * (Ordinal.omega0 * α + 1))`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2605_24379
lake exe axioms --module Papers.arxiv_2605_24379
```

## Formalization Notes

All items below concern minor typographical/formulation discrepancies in the compiled source `manuV1.tex` (`arXiv:2605.24379v1`). Both are locally repairable (repaired formulations are used throughout the main formalization so all downstream theorems hold unconditionally under standard Lean axioms), and each literal formulation is accompanied by a concrete counterexample theorem proved under standard Lean axioms.

### 1. Unrestricted Neighborhood-Rank Recursion (`manuV1.tex:417`)

- **Compiled source excerpt** (`manuV1.tex`, Section 2, line 417):
  When recalling the Allison–Panagiotopoulos neighborhood rank $\mathrm{rk}(V, U)$, clause (2) states:
  > $\mathrm{rk}(V, U) \le \beta$ for $\beta > 0$ if there is a $W \subseteq_1 G$ such that $\forall g \in G\; (\mathrm{rk}(V, gWg^{-1}) < \beta)$.
- **Discrepancy**: Quantifying over all $g \in G$ rather than $g \in U$, and omitting the intersection $U \cap gWg^{-1}$ in the recursive step, differs from Allison–Panagiotopoulos (Section 2, Proposition 2.3) and from the authors' own proofs in Section 3 (e.g. Lemma 3.3 at `manuV1.tex:489`, which works inside $g \in U$ and $U \cap gWg^{-1}$). Under the literal line-417 formula (`literalNhdsRank` in `BalancedEquivalence.lean`), any non-discrete group where a point stabilizer $V = G_a$ has trivial normal core $\{1\}$ satisfies $\mathrm{rk}(V, U) = \infty$ whenever $U \not\subseteq V$, violating Lemma 3.3, Corollary 3.7(1), and Theorem 3.9.
- **Counterexample theorem (`BalancedEquivalence.lean`)**:
  `Papers.arxiv_2605_24379.exists_closedSubgroup_permNat_refuting_literalNhdsRank` instantiates `errata1Subgroup` $\le \mathrm{Sym}(\mathbb{N})$ (isomorphic to $\mathbb{Z}_2^{\mathbb{Z}} \rtimes \mathbb{Z}$), proving under standard Lean axioms that it is closed, $2$-CLI, and $3$-balanced under the standard definition, yet satisfies `literalNhdsRank G (permPointStabilizer G a) (permSubgroupOpenSubgroup G 1) = ⊤` and `literalGroupRk G = ⊤` (with every $b \in G_{\langle 1 \rangle} \cdot a$ having `literalNhdsRank G (permPointStabilizer G b) (permSubgroupOpenSubgroup G m) < 1` for large $m$, refuting the literal Lemma 3.3 implication).
- **Repair**: Define `nhdsRankLE` / `nhdsRank` in `PolishGroupFoundations.lean` with $g \in U$ and $U \cap gWg^{-1}$, matching Allison–Panagiotopoulos and Section 3's proofs.

### 2. Entry Domain in the Unitriangular Normal Subgroup $N$ (`manuV1.tex:2030`)

- **Compiled source excerpt** (`manuV1.tex`, Section 7, line 2030):
  When defining the closed normal subgroup $N \triangleleft U$ at the end of Section 7, the matrix description specifies the $(1, 3)$-entry $d$ alongside the $(2, 4)$- and $(1, 4)$-entries $e, f$ via:
  > $d, e, f \in G$
  (where $G = \mathbb{Z}^\omega$, whereas $U$ is defined at `manuV1.tex:1568` with $(1, 3)$-entry $d \in L = \mathrm{End}_c(\mathbb{Z}^\omega)$ and $e, f \in \mathbb{Z}^\omega$).
- **Discrepancy**: In $U$, the $(1, 3)$-coordinate takes values in the continuous endomorphism ring $L = \mathrm{End}_c(\mathbb{Z}^\omega)$, not directly in $G = \mathbb{Z}^\omega$. Under the natural diagonal embedding `diagEndZOmega : (ℕ → ℤ) →+ TopologicalAddEndZOmega` ($d \mapsto (x \mapsto (i \mapsto d_i x_i))$), the literal subgroup `unitriangularDiagNormalSubgroup` ($u = v = w = 0$, $x \in \mathrm{im}(\mathrm{diagEndZOmega})$) is indeed closed, normal, and abelian, **but $U / N$ is not abelian**: for $A_1$ with $u = E_{0,1}$ (`singleEndZOmega 0 1`) and $A_2$ with $v = 1$, the commutator $(A_2 A_1)^{-1}(A_1 A_2)$ has $(1, 3)$-entry $u \cdot 1 - 0 = E_{0,1}$, which is off-diagonal and therefore outside `diagEndZOmega.range`.
- **Counterexample theorems (`UnitriangularCounterexample.lean`)**:
  - `Papers.arxiv_2605_24379.isClosed_unitriangularDiagNormalSubgroup`, `instNormalUnitriangularDiagNormalSubgroup`, `isMulCommutative_unitriangularDiagNormalSubgroup` verify that `unitriangularDiagNormalSubgroup` is closed, normal, and abelian.
  - `Papers.arxiv_2605_24379.exists_noncomm_quotient_unitriangularDiagNormalSubgroup` and `Papers.arxiv_2605_24379.not_isMulCommutative_unitriangularDiagQuotient` prove under standard Lean axioms that `Unitriangular4 ⧸ unitriangularDiagNormalSubgroup` is non-abelian.
- **Repair**: Formalize Theorem 5.3 / Theorem 1.3 using `unitriangularNormalSubgroup` ($u = v = w = 0$, $x \in L$, $y, z \in \mathbb{Z}^\omega$, i.e. $d \in L$ and $e, f \in G$ as intended at `manuV1.tex:2030`), under which both $N$ and $U / N$ are abelian non-archimedean Polish groups (`1`-CLI) and `exists_proper_three_cli_abelian_extension` holds unconditionally.
