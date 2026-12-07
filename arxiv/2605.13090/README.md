# Presentations and Representations of the Multi-Virtual Twin Group and Associated Subgroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vaibhav Keshari, Taher I. Mayassi, Madeti Prabhakar, and Mohamad N. Nasser, *Presentations and Representations of the Multi-Virtual Twin Group and Associated Subgroups* (`arXiv:2605.13090v1`), covering all definitions, lemmas, and theorems in Sections 2–5 together with formal counterexamples and adjusted formulations for five statement discrepancies documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

Five statement discrepancies in `main.tex` (`arXiv:2605.13090v1`) were identified during formalization, each documented with explicit counterexample theorems and sharp amended theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Section 2 remark $T_n \cong PT_n \rtimes S_n$ (`main.tex:206–208`) holds for $n = 2$ and fails for every $n \ge 3$.
2. Theorem 3.2 (`main.tex:496–508`) omits $\lambda_{i,j}^0 \lambda_{j,i}^0 = 1$ and $\lambda_{i,j}^0 \lambda_{c,d}^\gamma = \lambda_{c,d}^\gamma \lambda_{i,j}^0$ from its printed relation list.
3. Theorem 3.3 (`main.tex:621–640`) omits $(\kappa_{i,j}^0)^2 = 1$, $\kappa_{i,j}^0 \kappa_{c,d}^0 = \kappa_{c,d}^0 \kappa_{i,j}^0$, and $\kappa_{i,j}^0 \kappa_{c,d}^\gamma = \kappa_{c,d}^\gamma \kappa_{i,j}^0$ from its printed relation list.
4. Theorem 4.4(b) (`main.tex:1158–1160`) groups $\zeta_3, \zeta_4, \zeta_5$ with $\zeta_2$; in fact $\zeta_3, \zeta_4, \zeta_5$ are unconditionally irreducible for all $k \ge 1$, $n \ge 3$, and $y$.
5. Theorem 4.4(c) (`main.tex:1161–1162`, proof line `1300`) asserts unconditional irreducibility of $\zeta_6(z, y)$ and $\zeta_7(z, y)$; in fact both are reducible precisely when all $y_\beta$ equal a single nonzero scalar $y_0$ satisfying $y_0 z = 2$.

This section records mathematical discrepancies found in the compiled LaTeX source `main.tex` of Vaibhav Keshari, Taher I. Mayassi, Madeti Prabhakar, and Mohamad N. Nasser, *Presentations and Representations of the Multi-Virtual Twin Group and Associated Subgroups* (`arXiv:2605.13090v1`). Each discrepancy below is false under the paper's standing assumptions, witnessed in Lean 4 by explicit counterexample theorems proved under standard Lean axioms, and paired with a sharp amended statement.

---

### 1. Section 2 Background Remark: $T_n \cong PT_n \rtimes S_n$ (`main.tex:206–208`, `arXiv:2605.13090v1`)

- **Compiled statement**: Lines 205–208 state that for $n \ge 2$, the twin group admits a semidirect product decomposition $T_n \cong PT_n \rtimes S_n$.
- **Note**: The decomposition holds for $n = 2$ (where $PT_2 = \{1\}$ and $T_2 \cong S_2 \cong \mathbb{Z}_2$), but fails for every $n \ge 3$. Indeed, as a right-angled Coxeter group, $T_n$ has no nontrivial elements of order $3$, whereas any semidirect product $PT_n \rtimes_\varphi S_n$ for $n \ge 3$ contains an element of order $3$ coming from a $3$-cycle in $S_n$. Consequently, $\pi : T_n \to S_n$ admits no group-homomorphism section and $T_n$ is not isomorphic to $PT_n \rtimes_\varphi S_n$ for any action $\varphi : S_n \to \mathrm{Aut}(PT_n)$.
- **Formalized counterexamples and repair** (`Papers/arxiv_2605_13090/Overview.lean`, using `KnotTheory.TwinGroup.eq_one_of_pow_three_eq_one` from `PaperLib/KnotTheory/TwinGroup/Basic.lean`):
  - Base case ($n = 2$): `Papers.arxiv_2605_13090.twinGroupTwoMulEquivPureSemidirect`.
  - No section for $n \ge 3$: `Papers.arxiv_2605_13090.not_exists_section_twinGroup_permHom`.
  - No semidirect product isomorphism for any action ($n \ge 3$): `Papers.arxiv_2605_13090.not_nonempty_twinGroup_mulEquiv_pureSemidirect`.
  - By contrast, the virtual splitting $VT_n \cong PVT_n \rtimes S_n$ (`main.tex:250`) holds for all $n$ (`Papers.arxiv_2605_13090.vtMulEquivPvtSemidirect`).

---

### 2. Theorem 3.2: Presentation of $M_kVPT_n$ (`main.tex:496–508`, `arXiv:2605.13090v1`)

- **Compiled statement**: Theorem 3.2 gives generators $\lambda_{i,j}^0$ ($1 \le i \neq j \le n$) and $\lambda_{i,j}^\beta$ ($1 \le i < j \le n$, $1 \le \beta \le k - 1$) subject to the seven relation families (3.10)–(3.16) on `main.tex:499–507`.
- **Note**: Two families of type-$0$ relations are omitted from the printed list (3.10)–(3.16):
  1. Inversion of type-$0$ generators: $\lambda_{i,j}^0 \lambda_{j,i}^0 = 1$ for $i \neq j$ (derived during the Reidemeister–Schreier computation from $s_r^2 = 1$ on `main.tex:535–538`, but absent from the theorem display).
  2. Mixed far commutation between type-$0$ and positive-type generators: $\lambda_{i,j}^0 \lambda_{c,d}^\gamma = \lambda_{c,d}^\gamma \lambda_{i,j}^0$ for pairwise distinct $i, j, c, d$ and $1 \le \gamma \le k - 1$ (since (3.11) restricts $1 \le \alpha \le \gamma \le k - 1$).
- **Formalized counterexamples and repair** (`Papers/arxiv_2605_13090/PurePresentation.lean`):
  - At $(k, n) = (1, 2)$, the literal relation set (3.10)–(3.16) is empty (`literalPureTwinRels_1_2_eq_empty`), so the literal presented group `LiteralPureMultiVirtualTwinGroup 1 2` is free of rank $2$ and non-abelian (`literalPure_1_2_nonabelian`), whereas $M_1VPT_2 \cong \mathbb{Z}$ is abelian (`pureSubgroup_1_2_comm`); hence they are not isomorphic (`Papers.arxiv_2605_13090.not_nonempty_mulEquiv_literalPure_pureSubgroup_1_2`).
  - At $(k, n) = (2, 4)$, the literal presentation does not force $\lambda_{0,1}^0$ and $\lambda_{2,3}^1$ to commute (`Papers.arxiv_2605_13090.literalPure_zero_pos_not_commute_2_4`), whereas they commute in $M_2VPT_4$ (`Papers.arxiv_2605_13090.pureGen_zero_pos_commute_2_4`).
  - Adjusted formulation: adjoining both omitted relation families yields `PureTwinRel` and `PureMultiVirtualTwinGroup`, which is isomorphic to $M_kVPT_n$ for all $k \ge 1$ and $n \in \mathbb{N}$ (`Papers.arxiv_2605_13090.purePresentationEquiv`).

---

### 3. Theorem 3.3: Presentation of $M_kVHT_n$ (`main.tex:621–640`, `arXiv:2605.13090v1`)

- **Compiled statement**: Theorem 3.3 gives generators $\kappa_{i,j}^0$ ($1 \le i \neq j \le n$) and $\kappa_{i,j}^\beta$ ($1 \le i < j \le n$, $1 \le \beta \le k - 1$) subject to the six relation families (3.17)–(3.22) on `main.tex:624–639`.
- **Note**: Three families of type-$0$ relations are omitted from the printed list (3.17)–(3.22):
  1. Involution of type-$0$ generators: $(\kappa_{i,j}^0)^2 = 1$ for $i \neq j$.
  2. Type-$0$ far commutation: $\kappa_{i,j}^0 \kappa_{c,d}^0 = \kappa_{c,d}^0 \kappa_{i,j}^0$ for pairwise distinct $i, j, c, d$.
  3. Mixed far commutation: $\kappa_{i,j}^0 \kappa_{c,d}^\gamma = \kappa_{c,d}^\gamma \kappa_{i,j}^0$ for pairwise distinct $i, j, c, d$ and $1 \le \gamma \le k - 1$.
- **Formalized counterexamples and repair** (`Papers/arxiv_2605_13090/SemiPurePresentation.lean`):
  - For $k = 1$, every printed relation (3.17)–(3.22) quantifies over $\alpha, \beta \in \{1, \dots, k - 1\} = \emptyset$, so the literal relation set is empty (`literalSemiPureTwinRels_one_eq_empty`). At $(k, n) = (1, 2)$, the literal group admits a nontrivial homomorphism to $\mathbb{Z}_3$, whereas every generator of $M_1VHT_2$ has order dividing $2$, so they are not isomorphic (`Papers.arxiv_2605_13090.not_nonempty_mulEquiv_literalSemiPure_semiPureSubgroup_1_2`).
  - At $(k, n) = (1, 4)$, $\kappa_{0,1}^0$ and $\kappa_{2,3}^0$ fail to commute in the literal presentation (`Papers.arxiv_2605_13090.literalSemiPure_zero_far_not_commute_1_4`), whereas they commute in $M_1VHT_4$ (`Papers.arxiv_2605_13090.semiPureGen_zero_far_commute_1_4`).
  - At $(k, n) = (2, 4)$, $\kappa_{0,1}^0$ and $\kappa_{2,3}^1$ fail to commute in the literal presentation (`Papers.arxiv_2605_13090.literalSemiPure_zero_pos_not_commute_2_4`), whereas they commute in $M_2VHT_4$ (`Papers.arxiv_2605_13090.semiPureGen_zero_pos_commute_2_4`).
  - Adjusted formulation: adjoining all three omitted type-$0$ relation families yields `SemiPureTwinRel` and `SemiPureMultiVirtualTwinGroup`, which is isomorphic to $M_kVHT_n$ for all $k \ge 1$ and $n \in \mathbb{N}$ (`Papers.arxiv_2605_13090.semiPurePresentationEquiv`).

---

### 4. Theorem 4.4(b): Irreducibility of $\zeta_3, \zeta_4, \zeta_5$ (`main.tex:1158–1160` and `1174–1175`, `arXiv:2605.13090v1`)

- **Compiled statement**: Theorem 4.4(b) (`main.tex:1158–1160`) asserts that for $k \ge 1$ and $n \ge 3$, if $\zeta$ is equivalent to one of $\zeta_2, \zeta_3, \zeta_4, \zeta_5$, then $\zeta$ is reducible if and only if $y_{\beta_1} = y_{\beta_2}$ for all $0 \le \beta_1, \beta_2 \le k - 1$. The proof (`main.tex:1174–1175`) checks $\zeta_2$ and states that $\zeta_3, \zeta_4, \zeta_5$ follow by similar arguments.
- **Note**: The equivalence holds for $\zeta_2$ (`isIrreducibleMatrixRep_zeta2_iff`, `not_isIrreducibleMatrixRep_zeta2_iff`), where $\zeta_2(s_i) = I_n$ fixes every subspace. However, after diagonal gauge conjugation putting all $\rho_i^\beta$ into standard coordinate transpositions (when all $y_\beta$ coincide), the only nontrivial proper $S_n$-invariant subspaces of $\mathbb{C}^n$ ($n \ge 3$) are the constant line $\mathbb{C}(1, \dots, 1)^T$ and the augmentation hyperplane $H = \{w \in \mathbb{C}^n \mid \sum_r w_r = 0\}$. In $\zeta_3, \zeta_4, \zeta_5$, the real twin generators $s_i$ act on coordinates $\{i, i + 1\}$ by $\mathrm{diag}(1, -1)$, $\mathrm{diag}(-1, 1)$, and $\mathrm{diag}(-1, -1)$ respectively, none of which preserves either subspace for $n \ge 3$. Therefore $\zeta_3(y)$, $\zeta_4(y)$, and $\zeta_5(y)$ are unconditionally irreducible for all $k \ge 1$, $n \ge 3$, and $y : \mathrm{Fin}\,k \to \mathbb{C}^\times$, even when all $y_\beta$ are equal.
- **Formalized counterexamples and repair** (`Papers/arxiv_2605_13090/Irreducibility.lean`):
  - Concrete counterexamples at $(k, n) = (1, 3)$ and $y_\beta = 1$: `Papers.arxiv_2605_13090.counterexample_theorem_4_4_b_zeta3`, `Papers.arxiv_2605_13090.counterexample_theorem_4_4_b_zeta4`, `Papers.arxiv_2605_13090.counterexample_theorem_4_4_b_zeta5`.
  - Adjusted formulation: `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta3`, `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta4`, `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta5`, combined with `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta2_iff` in `Papers.arxiv_2605_13090.theorem_4_4`.

---

### 5. Theorem 4.4(c): Reducible Locus of $\zeta_6$ and $\zeta_7$ (`main.tex:1161–1162` and `1300`, `arXiv:2605.13090v1`)

- **Compiled statement**: Theorem 4.4(c) (`main.tex:1161–1162`) asserts that for $k \ge 1$ and $n \ge 3$, if $\zeta$ is equivalent to $\zeta_6(z, y)$ or $\zeta_7(z, y)$ ($z \in \mathbb{C}^\times$), then $\zeta$ is irreducible.
- **Note**: In the proof on `main.tex:1300`, the computation writes
  $$\zeta_6'(s_1)(e_2 - e_3) + (e_2 - e_3) = y z \, e_1,$$
  omitting the term $-2 e_3$. Because $\zeta_6'(s_1)$ acts on $(e_1, e_2, e_3)$ via $\bigl(\begin{smallmatrix} 1 & yz & 0 \\ 0 & -1 & 0 \\ 0 & 0 & 1 \end{smallmatrix}\bigr)$, the exact value is
  $$\zeta_6'(s_1)(e_2 - e_3) + (e_2 - e_3) = y z \, e_1 - 2 e_3$$
  (`Papers.arxiv_2605_13090.zeta6_twinGen_zero_diff_add`). When all $y_\beta$ coincide with a single scalar $y_0 \in \mathbb{C}^\times$ and $y_0 z = 2$, this vector is $2(e_1 - e_3)$, which still lies in the augmentation hyperplane $H = \{w \in \mathbb{C}^n \mid \sum_r w_r = 0\}$: indeed $\zeta_6'$ preserves $H$ (both column sums of $\bigl(\begin{smallmatrix} 1 & 2 \\ 0 & -1 \end{smallmatrix}\bigr)$ equal $1$), while $\zeta_7'$ fixes the constant vector $(1, \dots, 1)^T$ (both row sums of $\bigl(\begin{smallmatrix} -1 & 2 \\ 0 & 1 \end{smallmatrix}\bigr)$ equal $1$). Thus $\zeta_6(z, y)$ and $\zeta_7(z, y)$ are reducible if and only if all $y_\beta$ are equal to a common unit $y_0$ with $y_0 z = 2$.
- **Formalized counterexamples and repair** (`Papers/arxiv_2605_13090/Irreducibility.lean`):
  - Exact evaluation showing the missing $-2e_3$ term: `Papers.arxiv_2605_13090.zeta6_twinGen_zero_diff_add`.
  - Concrete reducible counterexamples at $(k, n) = (1, 3)$, $y_\beta = 1$, $z = 2$: `Papers.arxiv_2605_13090.counterexample_theorem_4_4_c_zeta6`, `Papers.arxiv_2605_13090.counterexample_theorem_4_4_c_zeta7`.
  - Adjusted formulation: `Papers.arxiv_2605_13090.not_isIrreducibleMatrixRep_zeta6_iff`, `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta6_iff`, `Papers.arxiv_2605_13090.not_isIrreducibleMatrixRep_zeta7_iff`, `Papers.arxiv_2605_13090.isIrreducibleMatrixRep_zeta7_iff`, and `Papers.arxiv_2605_13090.theorem_4_4`.

## Source & Attribution

- **Title**: *Presentations and Representations of the Multi-Virtual Twin Group and Associated Subgroups*
- **Author(s)**: Vaibhav Keshari, Taher I. Mayassi, Madeti Prabhakar, Mohamad N. Nasser
- **Copyright**: Copyright © 2026 Vaibhav Keshari, Taher I. Mayassi, Madeti Prabhakar, Mohamad N. Nasser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13090 (`arXiv:2605.13090v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Carriers

- `PaperLib.KnotTheory.TwinGroup.Basic`: `KnotTheory.TwinGroup`, `KnotTheory.TwinGroup.pureSubgroup`, `KnotTheory.TwinGroup.eq_one_of_pow_three_eq_one`, `KnotTheory.VirtualTwinGroup`, `KnotTheory.VirtualTwinGroup.pureSubgroup`.
- `PaperLib.KnotTheory.TwinGroup.LocalRep`: `Matrix.blockTwo`, `Matrix.GeneralLinearGroup.blockTwo`, `Matrix.GeneralLinearGroup.gaugeDiag`, `Representation.IsHomogeneousTwoLocalRep`, irreducibility transfer and basis-span lemmas.
- `PaperLib.KnotTheory.TwinGroup.TwoLocal`: `MonoidHom.mulEquivSemidirectOfSection`, `KnotTheory.VirtualTwinGroup.mulEquivPureSemidirect`, `KnotTheory.VirtualTwinGroup.mulEquivSemiPureSemidirect`.
- `PaperLib.RepresentationTheory.Rep.MatrixRepresentation`: `Representation.ofMatrixGL`, `Representation.IsIrreducibleMatrixRep`, `Representation.matrixIntertwinerTorsorEquiv`.
- `TauCeti.GroupTheory.PresentedGroup`, `TauCeti.GroupTheory.Perm.Coxeter`, `TauCeti.GroupTheory.SpecificGroups.Braid.Basic`.

## Module Map

All declarations for this paper live inside `namespace Papers.arxiv_2605_13090` and are exported through [`Papers/arxiv_2605_13090.lean`](Papers/arxiv_2605_13090/):

| Module | Paper Section | Contents |
|---|---|---|
| `Overview.lean` | Section 2 (`main.tex:148–303`) | $T_0, T_1, T_2 \cong \mathbb{Z}_2$, $T_3 \cong D_\infty$; $T_n \cong PT_n \rtimes S_n$ base case $n = 2$ and non-splitting obstruction for $n \ge 3$; $PVT_n$ presentation and $VT_n \cong PVT_n \rtimes S_n$; Definitions 2.1–2.2 ($h$-local representations) |
| `MultiVirtualDefs.lean` | Section 3 (`main.tex:305–408, 596–605`) | Presentation of $M_kVT_n$ ((3.1)–(3.9)), Figure 4 word, projections $\Phi_{n,k}$ and $\Psi_{n,k}$, subgroups $M_kVPT_n$ and $M_kVHT_n$, semidirect decompositions, Schreier transversal $\Lambda_n$ |
| `PureConjugation.lean` | Section 3 (`main.tex:397–494, 608–620`) | Pure generators $\lambda_{i,j}^\alpha$, semi-pure generators $\kappa_{i,j}^\alpha$, and symmetric-group conjugation equivariance (Lemma 3.1) |
| `PurePresentation.lean` | Section 3 (`main.tex:496–594`) | Theorem 3.2: literal and completed presentations of $M_kVPT_n$, counterexamples to the printed relation list, and isomorphism `purePresentationEquiv` |
| `SemiPurePresentation.lean` | Section 3 (`main.tex:621–646`) | Theorem 3.3: literal and completed presentations of $M_kVHT_n$, counterexamples to the printed relation list, and isomorphism `semiPurePresentationEquiv` |
| `Classification.lean` | Section 4 (`main.tex:650–1104`) | Representation equivalence `RepEquiv`, the eight families $\zeta_1, \dots, \zeta_8$, and Theorem 4.1 classification |
| `InequivalenceAndFaithfulness.lean` | Section 4 (`main.tex:1072–1138`) | Pairwise inequivalence of $\zeta_1, \dots, \zeta_8$ and Theorem 4.2 unfaithfulness analysis |
| `Irreducibility.lean` | Section 4 (`main.tex:1149–1380`) | Theorem 4.4 irreducibility classification with concrete counterexamples and adjusted formulations for parts (b) and (c) |
| `PureThreeStrandReps.lean` | Section 5 (`main.tex:1384–1768`) | Generators and relations of $M_2VPT_3$, Definitions 5.1–5.2, and Theorems 5.3–5.4 |

## Source Correspondence

| Paper Item | Location (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2605_13090` | Notes |
|---|---|---|---|
| $T_2 \cong \mathbb{Z}_2$, $T_3 \cong D_\infty$ | `155–159` | `twinGroupTwoMulEquiv`, `twinGroupThreeMulEquiv` | Exact |
| $T_n \cong PT_n \rtimes S_n$ remark | `206–208` | `twinGroupTwoMulEquivPureSemidirect`, `not_exists_section_twinGroup_permHom`, `not_nonempty_twinGroup_mulEquiv_pureSemidirect` | Holds for $n = 2$, fails for $n \ge 3$ (see `## Formalization Notes`) |
| $PVT_n$ presentation & $VT_n \cong PVT_n \rtimes S_n$ | `238–251` | `PureVirtualTwinGroup`, `vtMulEquivPvtSemidirect`, `pvtPresentationEquiv` | Exact |
| Definitions 2.1 & 2.2 ($h$-local reps) | `256–301` | `IsHLocalSingleRep`, `IsHomogeneousHLocalSingleRep`, `IsHLocalTwoFamilyRep`, `IsHomogeneousHLocalTwoFamilyRep`, `IsHLocalIndexedRep`, `IsHomogeneousHLocalIndexedRep`, `isHomogeneousHLocalIndexedRep_two_iff` | Exact |
| $M_kVT_n$, $M_kVPT_n$, $M_kVHT_n$, $\Lambda_n$, Fig. 4 | `306–408, 596–605` | `MultiVirtualTwinGroup`, `exampleWordFig4`, `permHom`, `semiPermHom`, `pureSubgroup`, `semiPureSubgroup`, `mulEquivPureSemidirect`, `mulEquivSemiPureSemidirect`, `schreierSet`, `schreierSet_eq_range_permSection` | Exact |
| Lemma 3.1 | `410–494` | `MultiVirtualTwinGroup.permSection_conj_pureGen`, `MultiVirtualTwinGroup.conj_pureGen_of_mem_closure`, `MultiVirtualTwinGroup.permSection_conj_semiPureGen` | Exact |
| Theorem 3.2 | `496–594` | `LiteralPureMultiVirtualTwinGroup`, `PureMultiVirtualTwinGroup`, `purePresentationEquiv`, `not_nonempty_mulEquiv_literalPure_pureSubgroup_1_2`, `literalPure_zero_pos_not_commute_2_4` | Repaired with omitted type-$0$ relations (see `## Formalization Notes`) |
| Theorem 3.3 | `621–646` | `LiteralSemiPureMultiVirtualTwinGroup`, `SemiPureMultiVirtualTwinGroup`, `semiPurePresentationEquiv`, `not_nonempty_mulEquiv_literalSemiPure_semiPureSubgroup_1_2`, `literalSemiPure_zero_far_not_commute_1_4`, `literalSemiPure_zero_pos_not_commute_2_4` | Repaired with omitted type-$0$ relations (see `## Formalization Notes`) |
| Theorem 4.1 | `650–1104` | `zeta1`..`zeta8`, `theorem_4_1`, `pairwise_inequivalent_families` | Exact |
| Theorem 4.2 | `1108–1138` | `unfaithful_zeta1`..`unfaithful_zeta7`, `unfaithful_zeta8_of_mem`, `theorem_4_2` | Exact |
| Problem 4.3 | `1140–1142` | — | Open question on faithfulness of $\zeta_8$ for $a \notin \{-1, 0, 1\}$ (not a theorem) |
| Theorem 4.4 | `1149–1380` | `theorem_4_4`, `not_isIrreducibleMatrixRep_zeta1`, `isIrreducibleMatrixRep_zeta2_iff`, `isIrreducibleMatrixRep_zeta3`..`zeta5`, `isIrreducibleMatrixRep_zeta6_iff`, `isIrreducibleMatrixRep_zeta7_iff`, `isIrreducibleMatrixRep_zeta8_iff`, `counterexample_theorem_4_4_b_zeta3`..`zeta5`, `counterexample_theorem_4_4_c_zeta6`..`zeta7` | Adjusted formulations and counterexamples for parts (b) and (c) (see `## Formalization Notes`) |
| Section 5 generators & relations, Defs 5.1–5.2 | `1384–1615` | `lam12_0`..`lam13_1`, `m2vpt3_rel_1`..`m2vpt3_rel_10`, `closure_six_pureGens_eq_top`, `def5_1_case1`..`def5_1_case3`, `pureThreeRepCase1`..`pureThreeRepCase3` | Exact |
| Theorem 5.3 | `1618–1688` | `pureThreeRepZeta2`, `theorem_5_3` | Exact |
| Theorem 5.4 | `1690–1768` | `pureThreeRepZeta8`, `theorem_5_4` | Exact |
