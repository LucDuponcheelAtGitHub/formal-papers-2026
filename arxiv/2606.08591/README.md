# On the normal subgroups of a split extension (`arXiv:2606.08591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2606_08591`) of Prashun Kumar, *On the normal subgroups of a split extension* (`arXiv:2606.08591v1`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified while formalizing the compiled source `On_the_normal_subgroups_of_a_split_extension.tex` (`arXiv:2606.08591v1`). Every entry below reflects an assertion in the compiled text that admits a finite-group or representation counterexample under the paper's standing assumptions, together with the verified Lean counterexample and the repaired formalization in `Papers.arxiv_2606_08591`.

### 1. Corollary 2.2 (Section 2, line 200)

- **Compiled source text**: Characterizes normality of `$S = \hat{N} \rtimes \hat{Q}$` in `$G = N \rtimes Q$` by "`$\hat{N} \trianglelefteq G$`, `$\hat{Q} \trianglelefteq Q$` and `$[\hat{N}, Q] \leq \hat{N}$`."
- **Note**: In Proposition 2.1 (line 190), the four conditions are `$\hat{N} \trianglelefteq N$`, `$\hat{Q} \trianglelefteq Q$`, `$[N, \hat{Q}] \leq \hat{N}$`, and `$[\hat{N}, Q] \leq \hat{N}$`. Combining `$\hat{N} \trianglelefteq N$` and `$[\hat{N}, Q] \leq \hat{N}$` gives `$\hat{N} \trianglelefteq G$`, leaving `$[N, \hat{Q}] \leq \hat{N}$` as the remaining condition; repeating `$[\hat{N}, Q] \leq \hat{N}$` instead is a typographical swap that drops `$[N, \hat{Q}] \leq \hat{N}$`.
- **Lean counterexample**: `NormalCriteria.counterexample_cor_normal_subgroups_unrepaired` exhibits `$G = C_3 \rtimes C_2 \cong S_3$` (`N = Multiplicative (ZMod 3)`, `Q = Multiplicative (ZMod 2)`) with `$\hat{N} = 1$` and `$\hat{Q} = C_2$`. All three stated conditions hold (`1 ◁ G`, `C_2 ◁ C_2`, `[1, C_2] ≤ 1`), yet `$1 \rtimes C_2$` is not normal in `$S_3$`.
- **Amended formalization**: `NormalCriteria.cor_normal_subgroups` replaces `$[\hat{N}, Q] \leq \hat{N}$` by `$[N, \hat{Q}] \leq \hat{N}$` (with `NormalCriteria.cor_normal_subgroups_commutator` deriving normality of `$[N, Q] \rtimes \hat{Q}$` for `$\hat{Q} \trianglelefteq Q$`).

### 2. Theorem 2.3(ii) Converse (Section 2, lines 215 and 218)

- **Compiled source text**: Branch (ii) states "`$S$` is a subgroup of `$C_Q(N)$`", and line 218 states: "Conversely the subgroups of `$G$` described in `$(\mathrm{i})$`, `$(\mathrm{ii})$` and `$(\mathrm{iii})$` are normal in `$G$`."
- **Note**: A subgroup `$S \leq C_Q(N)$` is normal in `$G = N \rtimes Q$` if and only if `$S \trianglelefteq Q$` as well. Normality in `$Q$` is automatic when `$C_Q(N)$` is abelian or `$S = C_Q(N)$`, but fails in general when `$C_Q(N)$` is non-abelian.
- **Lean counterexample**: `NormalCriteria.counterexample_split_extension_centralizer_not_normal` constructs `$G = C_5 \times S_3$` (`N = C_5`, `Q = S_3` with trivial action, `\gcd(5, 6) = 1`), where `$C_Q(N) = S_3$` and the order-`2` subgroup `$S = \langle (0\ 1) \rangle \leq C_Q(N)$` is not normal in `$G$`.
- **Amended formalization**: `SplitExtension.thm_normal_subgroup_of_split_extension` (for arbitrary finite coprime `N, Q`) and `SplitExtension.thm_normal_subgroup_of_split_extension_of_solvable` include `Q'.Normal` in branch `(ii)` for the biconditional equivalence, while `SplitExtension.thm_normal_subgroup_of_split_extension_forward` also records the verbatim forward trichotomy.

### 3. Proposition 2.4(i) Transversal Convention (Section 1 line 180 and Section 2 lines 242–252)

- **Compiled source text**: Section 1 (line 180) defines "`$a^x = x a x^{-1}$`" and states "By transversal of `$K$` in `$G$`, we always mean right transversal of `$K$` in `$G$`." Proposition 2.4(i) states that for `$\hat{H} \trianglelefteq H$` and a transversal `$T$` of `$C_N(\hat{H})$` in `$N$`, `$\mathcal{L} = \{\hat{H}^t \mid t \in T\}$` is a complete and irredundant list of conjugates of `$\hat{H}$` in `$G = N \rtimes H$`.
- **Note**: Under left conjugation `$x a x^{-1}$`, the proof (line 251) factors `$a \in N$` as `$a = t a'$` with `$a' \in C_N(\hat{H})$` and `$t \in T$`, which requires `$T$` to be a **left** coset transversal (`t C_N(\hat{H})`) rather than a right coset transversal (`C_N(\hat{H}) t`). With a right transversal, distinct elements of `$T$` can lie in the same left coset of `$C_N(\hat{H})$`, giving repeated conjugates and omitting others.
- **Lean counterexample**: `NormalCriteria.counterexample_complete_conjugates_right_transversal` takes `$N = S_3$`, `$H = C_2$` acting by conjugation by `$(0\ 1)$`, `$\hat{H} = C_2$`, and the right transversal `$T = \{1, (1\ 2), (0\ 2\ 1)\}$` of `$C_N(\hat{H}) = \langle (0\ 1) \rangle$` in `$S_3$`: `$\{\hat{H}^t \mid t \in T\}$` has cardinality `2` rather than `3` (since `$(1\ 2)^{-1}(0\ 2\ 1) = (0\ 1) \in C_N(\hat{H})$`), omitting `$\hat{H}^{(0\ 2)}$`.
- **Amended formalization**: `NormalCriteria.prop_complete_conjugates` states Proposition 2.4(i)–(ii) for a left coset transversal (`Subgroup.IsComplement (T : Set N) (centralizerInN φ H' : Set N)`), matching the conjugation convention `$t x t^{-1}$`.

### 4. Proposition 4.1(i)–(ii) Non-Triviality of `$M_1, \dots, M_k$` (Section 4, lines 325–326)

- **Compiled source text**: Part (i) writes `$P = M_0 \times M_1 \times \cdots \times M_k$` where `$Q$` acts trivially on `$M_0$` and `$M_1, \dots, M_k$` are irreducible `$\mathbb{Z}_p Q$`-modules; part (ii) states `$\dim(M_1) = \dim(M_i) = d = \mathrm{ord}(p \bmod q)$` for all `$1 \leq i \leq k$`.
- **Note**: Without requiring `$M_0 = C_P(Q)$` (equivalently, requiring every `$M_i$` for `$1 \leq i \leq k$` to be a **non-trivial** irreducible `$\mathbb{Z}_p Q$`-module), a `1`-dimensional trivial summand can be labeled as `$M_1$` rather than absorbed into `$M_0$`, in which case `$\dim(M_1) = 1 \neq \mathrm{ord}(p \bmod q)$` whenever `$q \nmid p - 1$`.
- **Lean counterexample**: `CentralizersVariety.counterexample_prop_centralizers_trivial_summand` exhibits `$p = 2, q = 3$` (`\mathrm{ord}(2 \bmod 3) = 2`), `$Q = C_3$` acting trivially on `$P = \mathbb{F}_2$`, `$M_0 = 0$`, and `$M_1 = P$`: `$M_1$` is irreducible over `$\mathbb{F}_2[C_3]$`, yet `$\dim_{\mathbb{F}_2}(M_1) = 1 \neq 2$`.
- **Amended formalization**: `CentralizersVariety.prop_centralizers_of_subgroup` sets `$M_0 = C_P(Q)$` (`θ.invariants`) so that `$M_1, \dots, M_k$` are non-trivial simple `$\mathbb{F}_p[Q]$`-modules and have `(ZMod p)`-dimension `modOrder p q`.

### 5. Section 4, Remark 1 Matrix Criterion (lines 345–347)

- **Compiled source text**: For the matrix `$[a_{ij}]$` of `$x \in Q$` with respect to the basis `$\mathcal{B} = \{b_1, \dots, b_\alpha\}$`, Remark 1 asserts: "Then `${b_i}^x = b_i$` if and only if the `$a_{ii} = 1$`."
- **Note**: `${b_i}^x = b_i$` implies `$a_{ii} = 1$`, but the converse fails when column `$i$` has nonzero off-diagonal entries: `${b_i}^x = b_i$` holds if and only if `$a_{ii} = 1$` and `$a_{ji} = 0$` for all `$j \neq i$`.
- **Lean counterexample**: `CentralizersVariety.counterexample_remark_matrix_diagonal_not_iff` uses `$p = 2, q = 3$`, `$P = \mathbb{F}_2^2$` (an irreducible `$\mathbb{F}_2[C_3]$`-module with `$C_P(C_3) = 0$`), and `$x \in C_3$` acting via the companion matrix `[[0, 1], [1, 1]]` in the standard basis `$\{e_0, e_1\}$`: the `(1, 1)` entry is `$a_{11} = 1$`, yet `$e_1^x = (1, 1) \neq e_1$`.
- **Amended formalization**: `CentralizersVariety.matrix_fixed_iff_col_eq_single` proves `$\theta(x)(B_i) = B_i \iff \forall j,\, a_{ji} = \delta_{ji}$` using `LinearMap.toMatrix`, while `CentralizersVariety.centralizer_eq_span_inter_fixed` formalizes the basis-span centralizer intersection formula.

### 6. Proposition 4.6(i), (iii) and Proof (Section 4, lines 445–464)

- **Compiled source text**: For an irreducible `$\mathbb{Z}_p Q$`-module `$M$`, an isotypic module `$U = U_1 \times \cdots \times U_k$` of type `$M$`, `$d = \mathrm{ord}(p \bmod q)$`, and `$\mathbb{F} = \mathbb{F}_{p^d}$`, Proposition 4.6 states: (i) for an irreducible submodule `$V \le U$` and `$1 \neq v \in V$`, there exists `$\gamma \in \mathrm{GL}(U)$` such that "`$\{v, \gamma^p(v), \dots, \gamma^{p^{d-1}}(v)\}$`" (sentence truncated; the proof at lines 457–460 sets `$\gamma = \theta(x)$` for non-trivially acting `$x \in Q$` and claims the set is a basis of `$V$`); and (iii) there is a bijection between irreducible `$\mathbb{Z}_p Q$`-submodules of `$U$` and `1`-dimensional `$\mathbb{F}$`-subspaces of `$\mathbb{F}^k$`.
- **Discrepancies**:
  1. *Missing non-triviality hypothesis on `$M$`* in (i) and (iii): if `$Q$` acts trivially on `$M$`, then `$\dim_{\mathbb{F}_p}(M) = 1$` instead of `$d = \mathrm{ord}(p \bmod q)$`, and simple `$\mathbb{Z}_p Q$`-submodules of `$U \cong M^k$` are `1`-dimensional `$\mathbb{F}_p$`-subspaces of `$\mathbb{F}_p^k$` rather than `1`-dimensional `$\mathbb{F}_{p^d}$`-subspaces of `$\mathbb{F}_{p^d}^k$`. (Proposition 4.6(ii) holds without assuming `$M$` is non-trivial.)
  2. *Truncated conclusion* in (i) (line 449): omits "is a `$\mathbb{Z}_p$`-basis of `$V$`."
  3. *Incorrect exponents `$\gamma^{p^j}(v)$` instead of `$\gamma^j(v)$`* (`0 \leq j < d`) in (i) and its proof (lines 449, 457, 460): since `$\gamma = \theta(x)$` has order `$q$` and `$\mathbb{F}_p[\gamma] \cong \mathbb{F}_{p^d}$`, the consecutive powers `$\{v, \gamma(v), \dots, \gamma^{d-1}(v)\}$` always form a `$\mathbb{Z}_p$`-basis of `$V$`. By contrast, the Frobenius-power family `$\{v, \gamma^p(v), \dots, \gamma^{p^{d-1}}(v)\}$` need not be linearly independent over `$\mathbb{F}_p$` and its `$\mathbb{F}_p$`-span need not be `$Q$`-invariant.
- **Lean counterexamples**:
  - `IsotypicSubmodules.counterexample_prop_isotypic_trivial_module` (`p = 2, q = 3`, `$d = 2$`, trivial `$M = \mathbb{F}_2$`, `$U = M^2$`): every simple submodule `$V \leq U$` has `$\dim_{\mathbb{F}_2}(V) = 1 \neq 2$` (so no `2`-element basis exists), and `$U$` has `3` simple `$\mathbb{F}_2[C_3]$`-submodules whereas `$\mathbb{F}_4^2$` has `5` `1`-dimensional subspaces (`IsEmpty` of bijection).
  - `IsotypicSubmodules.counterexample_prop_isotypic_frobenius_powers` (`p = 3, q = 13`, `$d = 3$`, `$Q = C_{13}$` acting irreducibly on `$M = \mathbb{F}_3^3$` via the companion matrix of `$X^3 - X - 1$`): for `$v = (1, 0, 0)$` and `$\gamma = \theta(\mathrm{ofAdd}\ 1)$`, `$v + \gamma^3(v) - \gamma^9(v) = 0$`, so `$\{v, \gamma^3(v), \gamma^9(v)\}$` is linearly dependent and its `$\mathbb{F}_3$`-span fails to be `$Q$`-invariant, whereas `$\{v, \gamma(v), \gamma^2(v)\}$` is an `$\mathbb{F}_3$`-basis of `$M$`.
- **Amended formalization**: `IsotypicSubmodules.prop_isotypic_irreducible_basis` and `IsotypicSubmodules.equivIrreducibleSubmodulesOneDimSubspaces` add the non-triviality hypothesis on `$M$`, complete part (i) with linear independence and spanning of `$V$`, and use consecutive powers `$\gamma^j(v)$` (`0 \leq j < d`). `IsotypicSubmodules.prop_isotypic_subdirect_product` proves part (ii) unconditionally.

### 7. Theorem 4.7 (Section 4, lines 484–495)

- **Compiled source text**: For a finite minimal non-nilpotent group `$G = N \rtimes K$` with `$|N| = p^\alpha$`, `$|K| = q^\beta$`, and `$K$` cyclic, branches (i) and (iii) state: (i) "`Either $S = N$ or $S \leq Z(N)$`" and (iii) "`$S = \hat{N} \times \hat{K}$ with $\hat{N} = N$ or $\hat{N} \leq Z(N)$ and $\hat{K} \leq \Phi(K)$`", asserting all such subgroups are normal in `$G$`.
- **Note**: By O. J. Schmidt's structure theorem for finite minimal non-nilpotent groups, `$C_K(N) = \Phi(K)$` and `$C_N(K) = \Phi(N) \leq Z(N)$`. When `$N$` is non-abelian, `$\Phi(N) = Z(N)$` holds and the stated `$Z(N)$` description is exact. However, when `$N$` is elementary abelian of rank at least `2`, `$Z(N) = N$` while `$\Phi(N) = 1$`, so proper subgroups of `$Z(N)$` need not be `$K$`-invariant and hence need not be normal in `$G$`.
- **Lean counterexample**: `MinimalNonNilpotentWitnesses.counterexample_minimal_non_nilpotent_center_not_normal` constructs `$G = V_4 \rtimes C_3 \cong A_4$` (`|V_4| = 2^2`, `|C_3| = 3^1`, `$C_3$` cyclic, `Group.IsMinimalNonNilpotent G`): here `$Z(V_4) = V_4$`, `$\Phi(V_4) = 1$`, and the proper subgroup `$S = \langle (1, 0) \rangle \leq Z(V_4)$` is not normal in `$A_4$`.
- **Amended formalization**: `MinimalNonNilpotent.thm_normal_subgroups_minimal_non_nilpotent` replaces `$Z(N)$` with `$\Phi(N)$` for arbitrary finite minimal non-nilpotent `$N \rtimes K$` (and expresses branch (iii) via commuting subgroups `N'` and `K'`), while `MinimalNonNilpotent.thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian` preserves the verbatim `$Z(N)$` characterization under `¬ IsMulCommutative N` using `MinimalNonNilpotent.frattini_eq_center_of_not_isMulCommutative`.

## Source & Attribution

- **Title**: *On the normal subgroups of a split extension*
- **Author(s)**: Prashun Kumar
- **Copyright**: Copyright © 2026 Prashun Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08591v1 (`arXiv:2606.08591v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coprime split extensions & Short's theorem**: Theorem 2.3 (`SplitExtension.thm_normal_subgroup_of_split_extension` and `SplitExtension.thm_normal_subgroup_of_split_extension_forward`) is formalized for arbitrary finite coprime groups `N` and `Q` by discharging `Group.IsSolvable N ∨ Group.IsSolvable Q` via the Feit–Thompson odd-order theorem (`PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`), while `SplitExtension.thm_normal_subgroup_of_split_extension_of_solvable` provides the standard-Lean-axioms specialization under `Group.IsSolvable N ∨ Group.IsSolvable Q` used in Sections 3 and 4 so that all Section 3–4 theorems depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Short's theorem (`[S1992, Theorem 2.3.2]`, cited in Section 4) is proved constructively in `ShortsTheorem.finrank_eq_orderOf_of_isSimpleModule`.
- **Source discrepancies & repairs**: Seven statement or proof discrepancies in the compiled LaTeX source are documented in `## Formalization Notes`, each paired with a compiling finite-group or representation counterexample and a repaired Lean theorem.

## Module Inventory

- `Papers/arxiv_2606_08591/Defs.lean`: shared definitions and `@[simp]` API (`semiProdSubgroup`, `centralizerInN`, `centralizerInQ`, `ContainsTransversal`, `cGroupAction`, `cGroupSemidirect`, `cGroupGenA`, `cGroupGenX`, `repMulAut`, `submoduleSubgroup`, `IsComponentOf`).
- `Papers/arxiv_2606_08591/NormalCriteria.lean`: Section 2 normality criteria (`Proposition 2.1`, `Corollary 2.2`, `Proposition 2.4`, `Corollary 2.5`) and Section 2 formalization notes counterexamples.
- `Papers/arxiv_2606_08591/SplitExtension.lean`: Section 2 Main Result (`Theorem 2.3`: `thm_normal_subgroup_of_split_extension`, `thm_normal_subgroup_of_split_extension_forward`, and standard-Lean-axioms specialization `thm_normal_subgroup_of_split_extension_of_solvable`) and order-`12` three-branch witness (`C_3 ⋊ C_4`).
- `Papers/arxiv_2606_08591/CyclicSylow.lean`: Section 3 Hölder–Burnside–Zassenhaus presentation (`exists_mulEquiv_cGroupSemidirect_of_isZGroup`, `isZGroup_cGroupSemidirect_iff`), normal subgroup classification for finite `IsZGroup` (`C`-groups) (`Theorem 3.1`: `thm_normal_subgroups_cGroupSemidirect`, `thm_normal_subgroups_of_isZGroup`), and order-`21` / order-`63` witnesses.
- `Papers/arxiv_2606_08591/ShortsTheorem.lean`: multiplicative-order API (`modOrder`), Maschke semisimplicity, Short's dimension and cyclic-restriction theorem (`finrank_eq_orderOf_of_isSimpleModule`), and `Group.IsElementaryAbelianPGroup` representation bridges (`repOfElemAbelian`, `semidirectEquivRep`).
- `Papers/arxiv_2606_08591/CentralizersVariety.lean`: Section 4 centralizer decomposition (`Proposition 4.1`: `prop_centralizers_of_subgroup`), `Remark 1` (`centralizer_eq_span_inter_fixed`, `matrix_fixed_iff_col_eq_single`), and Section 4 counterexamples (`p = 2, q = 3`).
- `Papers/arxiv_2606_08591/ElementaryAbelian.lean`: Section 4 isotypic component API (`Definition 4.2`), variety normal-subgroup classification (`Theorem 4.3`: `thm_normal_subgroups_in_variety` and `thm_normal_subgroups_in_variety_of_isElementaryAbelianPGroup`), multiplicity-one (`Corollary 4.4`) and `q ∣ p - 1` (`Corollary 4.5`) specializations, and order-`36` witness in `\mathfrak{A}_3\mathfrak{A}_2`.
- `Papers/arxiv_2606_08591/IsotypicSubmodules.lean`: Section 4 simple submodules of isotypic modules (`Proposition 4.6(i)–(iii)`: `prop_isotypic_irreducible_basis`, `prop_isotypic_subdirect_product`, `equivIrreducibleSubmodulesOneDimSubspaces`, `card_irreducibleSubmodules_of_isotypic`), `Remark 2` constructive synthesis (`normal_semiProdSubgroup_of_submodule_isCompl_invariants`, `remark_construct_normal_subgroup_of_isotypic`), and `Proposition 4.6` counterexamples (`p = 2, q = 3` and `p = 3, q = 13`).
- `Papers/arxiv_2606_08591/MinimalNonNilpotent.lean`: Section 4 Schmidt structure lemmas (`C_K(N) = Φ(K)`, `C_N(K) = Φ(N) ≤ Z(N)`, `Φ(N) = Z(N)` when non-abelian) and proper normal subgroup classification (`Theorem 4.7`: `thm_normal_subgroups_minimal_non_nilpotent`, `thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian`).
- `Papers/arxiv_2606_08591/MinimalNonNilpotentWitnesses.lean`: Section 4 (`Theorem 4.7`) counterexample (`A_4 ≅ V_4 ⋊ C_3`) and joint non-vacuity witnesses (`V_4 ⋊ C_9` and `Q_8 ⋊ C_3`).
- `## Formalization Notes`: compiled-source discrepancy log with Lean counterexamples and repairs.

## Source-to-Lean Correspondence

| Compiled Source Item (`On_the_normal_subgroups_of_a_split_extension.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Section 2, Proposition 2.1 (L189–191) | `NormalCriteria.prop_normal_subgroups` | Faithful |
| Section 2, Corollary 2.2 (L199–201) | `NormalCriteria.cor_normal_subgroups`, `cor_normal_subgroups_commutator` | Formalization note repaired (`[N, \hat{Q}] \le \hat{N}`) |
| Section 2, Theorem 2.3 (L210–219) | `SplitExtension.thm_normal_subgroup_of_split_extension`, `thm_normal_subgroup_of_split_extension_forward`, `thm_normal_subgroup_of_split_extension_of_solvable` | Formalization note repaired (`Q' \trianglelefteq Q` in converse of `(ii)`) |
| Section 2, Proposition 2.4 (L241–248) | `NormalCriteria.prop_complete_conjugates` | Formalization note repaired (left coset transversal) |
| Section 2, Corollary 2.5 (L259–261) | `NormalCriteria.cor_complete_conjugates` | Faithful |
| Section 3, HBZ metacyclic presentation (L271–278) | `CyclicSylow.exists_mulEquiv_cGroupSemidirect_of_isZGroup`, `isZGroup_cGroupSemidirect_iff`, `isMulCommutative_cGroupSemidirect_iff_eq_one_and_zero` | Faithful (on Mathlib `IsZGroup`) |
| Section 3, Theorem 3.1 (L283–292) | `CyclicSylow.thm_normal_subgroups_cGroupSemidirect`, `thm_normal_subgroups_cGroupSemidirect_of_coprime`, `thm_normal_subgroups_of_isZGroup` | Faithful |
| Section 4, Short's theorem (`[S1992, Theorem 2.3.2]`, L326 & L334–337) | `ShortsTheorem.finrank_eq_orderOf_of_isSimpleModule` | Faithful (proved constructively) |
| Section 4, Proposition 4.1 (L321–331) | `CentralizersVariety.prop_centralizers_of_subgroup` | Formalization note repaired (`M_1, \dots, M_k` non-trivial) |
| Section 4, Remark 1 (L345–347) | `CentralizersVariety.centralizer_eq_span_inter_fixed`, `matrix_fixed_iff_col_eq_single` | Formalization note repaired (full column `a_{ji} = \delta_{ji}`) |
| Section 4, Definition 4.2 (L353–355) | `Defs.IsComponentOf`, `ElementaryAbelian.isIsotypicOfType_iff_exists_linearEquiv_pi`, `IsComponentOf.isSimpleModule` | Faithful |
| Section 4, Theorem 4.3 (L384–394) | `ElementaryAbelian.thm_normal_subgroups_in_variety`, `thm_normal_subgroups_in_variety_of_isElementaryAbelianPGroup` | Faithful |
| Section 4, Corollary 4.4 (L414–423) | `ElementaryAbelian.cor_normal_subgroups_multiplicity_one` | Generalizes (biconditional) |
| Section 4, Corollary 4.5 (L427–437) | `ElementaryAbelian.exists_scalar_action_of_dvd_pred`, `cor_normal_subgroups_dvd_pred` | Faithful |
| Section 4, Proposition 4.6(i)–(iii) (L445–454) | `IsotypicSubmodules.prop_isotypic_irreducible_basis`, `prop_isotypic_subdirect_product`, `equivIrreducibleSubmodulesOneDimSubspaces`, `card_irreducibleSubmodules_of_isotypic` | Formalization notes repaired in (i), (iii); (ii) faithful |
| Section 4, Remark 2 (L471–473) | `IsotypicSubmodules.normal_semiProdSubgroup_of_submodule_isCompl_invariants`, `remark_construct_normal_subgroup_of_isotypic` | Faithful |
| Section 4, Theorem 4.7 (L484–495) | `MinimalNonNilpotent.thm_normal_subgroups_minimal_non_nilpotent`, `thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian` | Formalization note repaired (`\Phi(N)` in general; `Z(N)` when non-abelian) |
