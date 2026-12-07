# Lean 4 Formalization of `arXiv:2610.27846`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Péter P. Pálfy and Alex D. Simonyi, *"Finite groups with large
sum of element orders compared to cyclic groups"* (`arXiv:2610.27846`), compiled and verified with
zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Verified statement discrepancies in `Largesum.tex`
(`arXiv:2610.27846`), together with their formal counterexamples and adjusted formulations inside
`namespace Papers.arxiv_2610_27846` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Table 1, Row 12: Upper Bound for $\psi'(D_{2m})$ (Odd $m \ge 11$)

- **Source location**: `Largesum.tex:171` (Table 1, Row 12,
  `arXiv:2610.27846`).
- **Source statement**: For $D_{2m}$ with odd $m \ge 11$, Table 1 lists
  $$\psi'(D_{2m}) = \frac{1}{3} + \frac{2}{3} \cdot \frac{m}{\psi(m)} \in \left(\frac{1}{3}, \frac{133}{333}\right] \quad (0.3333\ldots, 0.3993\ldots],$$
  taking the upper endpoint from $m = 11$ ($\psi(11) = 111$, $\psi'(D_{22}) = 133/333$).
- **Note**: For odd $m \ge 11$, the ratio $m / \psi(m)$ is not maximized at $m = 11$: when
  $m = 15$, $\psi(15) = \psi(3)\psi(5) = 7 \cdot 21 = 147$, giving
  $$\psi'(D_{30}) = \frac{1}{3} + \frac{2}{3} \cdot \frac{15}{147} = \frac{59}{147} \approx 0.40136 > \frac{133}{333} \approx 0.39939.$$
  For all odd $m \ge 1$ outside $\{1, 3, 5, 7, 9, 11, 15\}$, we have $m / \psi(m) < 1 / 12$, so
  $5 / 49 = 15 / \psi(15)$ is the exact maximum of $m / \psi(m)$ for odd $m \ge 11$, and $59 / 147$ is
  the sharp upper bound for $\psi'(D_{2m})$.
- **Formal disproof and adjusted formulation**:
  - `Papers.arxiv_2610_27846.dihedral_fifteen_normalizedElementOrderSum_eq`
    (`Papers/arxiv_2610_27846/Preliminaries.lean:802`): proves $\psi'(D_{30}) = 59 / 147$.
  - `Papers.arxiv_2610_27846.dihedral_fifteen_normalizedElementOrderSum_gt`
    (`Papers/arxiv_2610_27846/Preliminaries.lean:817`): proves $133 / 333 < \psi'(D_{30})$.
  - `Papers.arxiv_2610_27846.dihedral_normalizedElementOrderSum_le_sharp`
    (`Papers/arxiv_2610_27846/Preliminaries.lean:823`) and
    `Papers.arxiv_2610_27846.table1_row12_props` (`Papers/arxiv_2610_27846/Tables.lean:423`):
    prove $\psi'(D_{2m}) \in (1/3, 59/147]$ for all odd $m \ge 11$ (attained at $m = 15$).
- **Impact on main theorem and corollaries**: None; every value remains strictly above $1/3$ and
  below $25/61$, so the Main Theorem, Corollary 1, and Corollary 2 are unaffected.

---

### 2. Prose Characterization of Minimum Cyclic Index $4$ (`Largesum.tex:216`)

- **Source location**: `Largesum.tex:216` (`arXiv:2610.27846`).
- **Source statement**: Referring to the groups in the Main Theorem (Tables 1 and 2), the prose
  note states that "the minimum index is exactly 4 precisely for the groups
  $(C_2 \times C_2) \rtimes C_{3^b}$, with $\psi'((C_2 \times C_2) \rtimes C_3) = \psi'(A_4) = 31/77$
  being the largest value of $\psi'$ for this series of groups."
- **Note**: Table 2, Row 7 (`Largesum.tex:197`) contains $C_2 \times C_2 \times C_2$, whose
  non-identity elements all have order $2$; thus every cyclic subgroup has order at most $2$ and
  index at least $4$ (attained by index-$4$ subgroups of order $2$), giving minimum cyclic index $4$
  while $|C_2^3| = 8 \ne 4 \cdot 3^b$.
- **Formal disproof and adjusted formulation**:
  - `Papers.arxiv_2610_27846.erratum_minCyclicIndex_eq_four_prose_false`
    (`Papers/arxiv_2610_27846/CyclicIndex.lean:1154`): refutes the stated equivalence over
    `InTable1 G ∨ InTable2 G` using $C_2 \times C_2 \times C_2$.
  - `Papers.arxiv_2610_27846.minCyclicIndex_eq_four_of_inTable_iff`
    (`Papers/arxiv_2610_27846/CyclicIndex.lean:1176`): proves that for $G$ in Table 1 or Table 2,
    `minCyclicIndex G = 4` holds if and only if $G \simeq^* (C_2 \times C_2) \rtimes C_{3^b}$
    ($b \ge 1$) or $G \simeq^* C_2 \times C_2 \times C_2$, and confirms the upper bound
    $\psi'(G) \le 31/77$ remains valid because $\psi'(C_2^3) = 15/43 < 31/77$.

---

### 3. Prose Characterization of Groups Without a Cyclic Subgroup of Index $2$ (`Largesum.tex:218-220`)

- **Source location**: `Largesum.tex:218-220` (`arXiv:2610.27846`).
- **Source statement**: Referring to the groups in Tables 1 and 2, the prose note states that "the
  3-groups in the list, as well as the groups $C_{3^{b-1}} \times (C_3 \rtimes C_{2^a})$ for
  $b \ge 2$, $a \ge 1$ are those which do not contain a cyclic subgroup of index 2, and the largest
  value of $\psi'$ among these groups is $\psi'(C_3 \times C_3) = 25/61$."
- **Note**: Both $(C_2 \times C_2) \rtimes C_{3^b}$ ($b \ge 1$, Table 1 Row 5, e.g. $A_4$ at
  $b = 1$) and $C_2 \times C_2 \times C_2$ (Table 2 Row 7) also belong to Tables 1 and 2 and have
  minimum cyclic-subgroup index $4$, so neither contains a cyclic subgroup of index $2$.
- **Formal disproof and adjusted formulation**:
  - `Papers.arxiv_2610_27846.erratum_no_index_two_prose_false`
    (`Papers/arxiv_2610_27846/CyclicIndex.lean:1201`): refutes the stated characterization over
    `InTable1 G ∨ InTable2 G` using $(C_2 \times C_2) \rtimes C_3$ and $C_2 \times C_2 \times C_2$.
  - `Papers.arxiv_2610_27846.two_lt_minCyclicIndex_of_inTable_iff`
    (`Papers/arxiv_2610_27846/CyclicIndex.lean:1268`) and
    `Papers.arxiv_2610_27846.not_exists_isCyclic_index_two_of_inTable_iff`
    (`Papers/arxiv_2610_27846/CyclicIndex.lean:1286`): prove the complete equivalence including
    Table 1 Row 1 ($b \ge 2$), Table 1 Row 5, Table 1 Row 10, Table 1 Row 11, and Table 2 Row 7,
    and confirm that $\psi'(G) \le 25/61$ (and hence Corollary 1) still holds since
    $15/43 < 31/77 < 25/61$.

## Source & Attribution

- **Title**: *Finite groups with large sum of element orders compared to cyclic groups*
- **Author(s)**: Péter P. Pálfy, Alex D. Simonyi
- **Copyright**: Copyright © 2026 Péter P. Pálfy, Alex D. Simonyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27846 (`arXiv:2610.27846v1`); arXiv math.GR (2026), submitted
  2026-10-20 (`Largesum.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (including its
  [Formalization Notes](#formalization-notes) section) are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope and Verification Summary

- **Axioms and completeness**: Every compiled theorem, proposition, lemma, corollary, table
  classification, value remark, and accumulation-point result in
  `Largesum.tex` (lines 1--631) is proved in full inside
  `namespace Papers.arxiv_2610_27846` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Canonical carriers**: Uses `Monoid.elementOrderSum`, `Nat.cyclicElementOrderSum`, and
  `Group.normalizedElementOrderSum` (`PaperLib.GroupTheory.ElementOrderSum.*`),
  `SplitMetacyclicGroup` and `ModularMaximalCyclicGroup`
  (`PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic` / `ModularPGroup`), `SemidihedralGroup`
  (`PaperLib.GroupTheory.SpecificGroups.Semidihedral`), `DihedralGroup` and `alternatingGroup`
  (`Mathlib`), and `QuaternionGroup` (`Mathlib` / `TauCeti`).
- **Standing convention and formalization notes repairs**: Following `Largesum.tex:43` (`n > 1`),
  `main_theorem` assumes `[Nontrivial G]`, while `exists_table_of_ge_one_div_three` gives the
  unrestricted decomposition $G \simeq^* G_0 \times C_m$ for every finite group $G$. Three minor
  statement discrepancies in Table 1 Row 12 (`Largesum.tex:171`, sharp upper bound $59/147$ at
  $D_{30}$ instead of $133/333$) and the pre-Corollary-1 prose remarks (`Largesum.tex:216,
  218-220`) are formally refuted and amended in [Formalization Notes](#formalization-notes); the Main
  Theorem, Corollary 1, and Corollary 2 hold unconditionally as stated.

## Module Structure and Source Map

- `Papers/arxiv_2610_27846.lean`: top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2610_27846/Defs.lean`: standing hypothesis `NoCyclicSylowInCenter` and cyclic-factor
  reduction `exists_mulEquiv_prod_noCyclicSylowInCenter_zmod`, minimum cyclic-subgroup index
  `minCyclicIndex`, explicit semidirect realizations (`V4SemidirectCyclic`, `C3SemidirectMod2`,
  `ZModSemidirectQuaternion`), `InTable1`, `InTable2`, and `psiPrimeSet`.
- `Papers/arxiv_2610_27846/Preliminaries.lean`: Section 1 Eq. (1), supermultiplicativity
  $\psi(nm) \ge \psi(n)\psi(m)$, totient bound $\psi(n) \ge n\varphi(n)$, Section 2 Lemmas 1--2,
  odd-order bounds on $m/\psi(m)$, exact $\psi'(D_{2m})$, and the $D_{30}$ counterexample + sharp
  $59/147$ repair for Table 1 Row 12.
- `Papers/arxiv_2610_27846/FirstSteps.lean`: Section 3, Eq. (2), Lemma 3, and Proposition 1.
- `Papers/arxiv_2610_27846/NormalSylow.lean`: Section 4, Eqs. (3) and (4), and Proposition 2.
- `Papers/arxiv_2610_27846/IndexTwo.lean`: Section 5, Eqs. (5) and (6), Table 3 six-type
  classification, pairwise non-isomorphism of the Sylow $2$-group types, and isomorphism uniqueness.
- `Papers/arxiv_2610_27846/Prop3.lean`: Section 5, Proposition 3, strictness $1/3 < \psi'$, and
  embedding into `InTable1 G ∨ InTable2 G`.
- `Papers/arxiv_2610_27846/ExceptionalCases.lean`: Section 6, Lemmas 4--6.
- `Papers/arxiv_2610_27846/ExceptionalCasesLv.lean`: Section 6, Eq. (7) and Lemma 7.
- `Papers/arxiv_2610_27846/TableEvaluations.lean` and
  `Papers/arxiv_2610_27846/TableIndexTwoEvaluations.lean`: exact cardinalities,
  `NoCyclicSylowInCenter`, and $\psi'$ formulas for all Table 1 and Table 2 families.
- `Papers/arxiv_2610_27846/Tables.lean`: complete Table 1 (Rows 1--12) and Table 2 (Rows 1--13)
  properties, converse implications to `NoCyclicSylowInCenter` and $1/3 < \psi'$, and mutual
  disjointness `inTable1_inTable2_disjoint`.
- `Papers/arxiv_2610_27846/MainTheorem.lean`: Main Theorem (Section 1 / Section 7), strictness
  `main_theorem_strict`, general finite-group classification `exists_table_of_ge_one_div_three`,
  Proposition 2 sharpness witness `(C_3 ⋊ C_4) × C_2`, oddness of $\psi(G)$ and exclusion of
  $\{1/3, 4/7, 1/2\}$, introductory formulas (`C_p × C_p`, `D_{2^a}`, `D_6`, `D_{12}`, `D_{14}`),
  and equal element-order distributions for the three coinciding series pairs.
- `Papers/arxiv_2610_27846/CyclicIndex.lean`: exact `minCyclicIndex` across Tables 1 and 2,
  product invariance, `(C_2 × C_2) ⋊ C_3 ≃* A_4`, disproofs and adjusted formulations of the two
  pre-Corollary-1 prose remarks (`Largesum.tex:216, 218-220`), index-at-most-4 corollary
  (`Largesum.tex:66-67`), and Corollary 1 (`Largesum.tex:222-225`).
- `Papers/arxiv_2610_27846/Accumulation.lean`: $\Psi' \subseteq (0, 1]$, strict decreasing chain
  and convergence of Corollary 2 (Section 1), Corollary 2 (`Largesum.tex:229-236`),
  $\{1/3, 4/7, 1/2\} \cap \Psi' = \emptyset$ and $3/7 \in \Psi' \cap \mathrm{acc}(\Psi')$, and
  $1/3 = \max \mathrm{acc}(\mathrm{acc}(\Psi'))$ (`Largesum.tex:91-95`).
