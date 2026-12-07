# A Note on Simple Actions of Small Monoids (`arXiv:2607.22946`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ramón H. Ruiz-Medina, *"A note on simple actions of small monoids"* (`arXiv:2607.22946v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `Simple_actions_over_small_monoids.tex` of `arXiv:2607.22946v1` (*"A note on simple actions of small monoids"*, by Ramón H. Ruiz-Medina).

### 1. Converse of Lemma 3 (Section 5, lines 1011–1031)

- **Source statement**: Lemma 3 asserts that for any non-empty partial $M$-set $\Omega$, $\Omega$ is simple if and only if $\Omega$ is indecomposable. In the proof of $(\Leftarrow)$, given a non-empty proper $M$-subset $\Lambda \subset \Omega$, the action is truncated on $\Omega \setminus \Lambda$ by setting $z \cdot_{(\Omega \setminus \Lambda)} m$ to undefined whenever $z \cdot_\Omega m \in \Lambda$, and it is claimed that $\Omega \cong \Lambda \sqcup (\Omega \setminus \Lambda)$ as partial $M$-sets.
- **Note**: As already noted in Section 2 (line 138) and exemplified in Section 3 (line 173), a total $M$-set can be indecomposable without being simple. Moreover, when $z \cdot_\Omega m = \lambda \in \Lambda$ for some $z \in \Omega \setminus \Lambda$, the inclusion $\Omega \setminus \Lambda \hookrightarrow \Omega$ is not a morphism of partial $M$-sets (and truncating $z \cdot_\Omega m$ can violate $(n m) \cdot z = n \cdot (m \cdot z)$).
- **Lean counterexample**: `Papers.arxiv_2607_22946.lemma3_converse_counterexample` (in `Papers/arxiv_2607_22946/GeneralResults.lean`) exhibits `orderTwoReset2Action` on `Fin 2` ($1 \mapsto (0, 1)$, $a \mapsto (1, 1)$), which is a total (hence partial) action that is indecomposable (`isIndecomposable_orderTwoReset2Action`) yet not simple (`not_isSimple_orderTwoReset2Action`).
- **Formalized statement**: `Papers.arxiv_2607_22946.lemma3_repaired_iff_of_compl_invariant` proves that $\Omega$ is simple if and only if $\Omega$ is indecomposable whenever the complement of every invariant subset is invariant (in particular when every $m \in M$ acts either as a unit or as $\bot$, and for all group actions `lemma3_repaired_iff_of_group`).

### 2. Indecomposability Labels in Sections 3 and 4.1 (lines 181, 241, 262)

- **Source statements**:
  1. Section 3, line 181 lists the $2$-element partial action of `OrderTwoMonoid` with $a \cdot x = x$ and $a \cdot y$ undefined as `Indecomposable: YES`.
  2. Section 4.1, line 262 lists the $2$-element partial action of $M_1$ with $(-1) \cdot x = y$, $(-1) \cdot y = x$, and $0 \cdot x = 0 \cdot y$ undefined as `Simple: YES` and `Indecomposable: NO` (and line 241 lists $0 \cdot x = 0 \cdot y = y$ as `Indecomposable: NO`).
- **Note**:
  1. For $a \cdot x = x$, $a \cdot y = \emptyset$, both $\{x\}$ and $\{y\}$ are non-empty invariant subsets partitioning $\{x, y\}$, so the action is decomposable (`Indecomposable: NO`).
  2. Every simple partial $M$-set is indecomposable (`lemma3_isSimple_imp_isIndecomposable`), so `m1SwapBot2Action` is indecomposable (`Indecomposable: YES`), and $0 \cdot x = 0 \cdot y = y$ has no partition into two non-empty invariant subsets (`Indecomposable: YES`), giving $2$ indecomposable isomorphism classes for $M_1$ on $|X| = 2$.
- **Lean witnesses**: `not_isIndecomposable_orderTwoMixed2Action` (`OrderTwoActions.lean`), `isSimple_m1SwapBot2Action` and `isIndecomposable_m1SwapBot2Action` (`M1M2Actions.lean`).

### 3. Action-Table & Isomorphism-Class Counts in Section 4 (lines 270–970)

- **Source statements & discrepancies**:
  1. **Section 4.1 ($M_1$, $|X| = 3$, lines 270, 330–340, 939)**: Reports `35` valid actions and `11` isomorphism classes. The $10$th listed table (of $11$), $(-1) \mapsto (y, x, z)$, $0 \mapsto (z, z, \emptyset)$, fails $(0 \cdot 0) \cdot x = 0 \cdot (0 \cdot x)$ (since $0 \cdot x = z$ is defined while $0 \cdot z$ is undefined) and has $S_3$-orbit size $3$; the true counts are `32` valid actions (`13` total, `19` partial) and `10` isomorphism classes (`4` total, `6` partial).
  2. **Section 4.2 ($M_2$, $|X| = 2, 3$, lines 378–460, 942–943)**: Reports `23` actions (`13` classes) on $|X| = 2$ and `57` actions (`14` classes) on $|X| = 3$. On $|X| = 2$, three listed tables (`a ↦ (x, x), 0 ↦ (x, y)` at line 400; `a ↦ (x, ∅), 0 ↦ (x, y)` at line 432; `a ↦ (x, ∅), 0 ↦ (x, x)` at line 437) fail $(0 \cdot a) \cdot y = 0 \cdot (a \cdot y)$, two entries repeat earlier classes (lines 422 and 427), and two genuine isomorphism classes are omitted. The true counts are `15` actions (`9` classes) on $|X| = 2$ and `102` actions (`24` classes) on $|X| = 3$.
  3. **Section 4.3 ($M_3$, $|X| = 2, 3$, lines 581, 614, 946–947)**: Line 581 states `5 actions, 3 classes` on $|X| = 2$ (whereas the five listed classes have orbit sizes $1 + 2 + 2 + 1 + 2 = 8$ actions), and the Global Summary table at line 947 lists `22` actions and `5` classes on $|X| = 3$ (repeating the total-only counts from line 614 instead of all `41` actions and `10` classes).
  4. **Sections 4.4–4.6 ($M_4, M_5, M_6$, lines 709–927, 958–968)**: Non-trivial partial actions where $\mathrm{dom}(a)$ and $\mathrm{dom}(b)$ differ properly (such as `m4OmittedMixed2Action` $a \mapsto (x, \emptyset)$, $b \mapsto (x, x)$ for $M_4$ and `m5OmittedPartial2Action` $a \mapsto (\emptyset, x)$, $b \mapsto (\emptyset, \emptyset)$ for $M_5$) are omitted from the tables. The exact counts proved in Lean are:
     - $M_4$: `10` actions (`6` classes) on $|X| = 2$, and `77` actions (`17` classes) on $|X| = 3$.
     - $M_5$: `8` actions (`5` classes) on $|X| = 2$, and `44` actions (`11` classes) on $|X| = 3$.
     - $M_6$: `7` actions (`5` classes) on $|X| = 2$, and `35` actions (`10` classes) on $|X| = 3$.
- **Lean witnesses**: `not_isActionTable_m1_row11`, `not_isActionTable_m2_row4`, `not_isActionTable_m2_row9`, `not_isActionTable_m2_row10`, `m4OmittedMixed2Action`, `m5OmittedPartial2Action`, and `order_three_global_summary_counts` (`M1M2Actions.lean`, `M3M4Actions.lean`, `M5M6Actions.lean`, `GeneralResults.lean`).

## Source & Attribution

- **Title**: *A note on simple actions of small monoids*
- **Author(s)**: Ramón H. Ruiz-Medina
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.22946 (`arXiv:2607.22946v1`); arXiv math.GR (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, classification theorems, orbit decompositions, and general structural results in `arXiv:2607.22946v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Partial and total actions of a monoid $M$ on a type $X$ are modeled using the general functorial carrier `PartialMonoidAction M X` (`PaperLib.GroupTheory.GroupAction.PartialMonoidAction`), representing monoid homomorphisms $M \to \mathrm{End}_{\mathbf{Par}}(X)$ (equivalently functors `SingleObj M ⥤ PartialFun`), together with `PartialMonoidAction.IsTotal` (equivalent to `MulAction M X`), `PartialMonoidAction.IsInvariant`, subaction restrictions `PartialMonoidAction.restrict`, `PartialMonoidAction.IsSimple`, and `PartialMonoidAction.IsIndecomposable`.

## Summary of Main Results

1. **Classification of small non-group monoids (`Monoids.lean`)**:
   - Up to multiplicative isomorphism (`≃*`), there is a unique non-group monoid of order $2$ (`OrderTwoMonoid`: $\{1, a\}$ with $a^2 = a$; `orderTwoMonoid_classification`, `orderTwoMonoid_classification_natCard`) and six non-group monoids of order $3$ (`MonoidM1` through `MonoidM6`, including `MonoidM3ᵐᵒᵖ ≃* MonoidM4` and all $15$ pairwise non-isomorphisms; `orderThreeMonoid_classification`, `orderThreeMonoid_classification_natCard`).
2. **Action tables, transport, and orbit-fiber reductions (`ActionTables.lean`, `OrbitReduction.lean`)**:
   - Bijection `actionEquivTable` between `PartialMonoidAction M (Fin n)` and `Option`-valued action tables `M → Fin n → Option (Fin n)`, conjugation characterization `nonempty_equiv_ofActionTable_iff` under `Equiv.Perm (Fin n)`, transport along arbitrary bijections `X ≃ Fin n`, and `S_3`-orbit decompositions (`idem3OrbitEquiv`, `invol3OrbitEquiv`) reducing `Fin 3` classification modulo $S_3$.
3. **Actions of the order-2 non-group monoid (`OrderTwoActions.lean`)**:
   - Complete classification on sets of cardinalities $1$ ($2$ actions, $2$ isomorphism classes, $2$ simple), $2$ ($6$ actions out of $9$ candidate tables, $4$ classes, $1$ indecomposable, $0$ simple), and $3$ ($23$ actions out of $64$ candidate tables, $7$ classes, $1$ indecomposable, $0$ simple), plus `orderTwo_no_simple_of_two_le_card` for $|X| \ge 2$.
4. **Actions of the six order-3 non-group monoids (`M1M2Actions.lean`, `M3M4Actions.lean`, `M5M6Actions.lean`)**:
   - Complete classification of partial and total actions on sets of cardinalities $1$, $2$, and $3$ for each of $M_1, \dots, M_6$, identifying all simple $2$-element actions (`m1SwapBot2Action`, `m3Simple2Action`, `m6Simple2Action`) and proving absence of simple actions for $|X| \ge 3$ (and $|X| \ge 4$ for arbitrary order-$3$ monoids).
5. **General structural theorems (`GeneralResults.lean`)**:
   - **Lemma 1** (`lemma1_natCard_le_of_isSimple`, `lemma1_card_le_of_isSimple`): $|X| \le |M|$ for any non-empty simple partial or total $M$-set over a finite monoid $M$.
   - **Lemma 2 & Final Remark** (`lemma2_subaction_isTotal`, `lemma2_no_hom_nonTotal_to_total`): every sub-$M$-set of a total $M$-set is total, and no genuinely partial $M$-set admits a morphism into a total one.
   - **Lemma 3 & sharp converse** (`lemma3_isSimple_imp_isIndecomposable`, `lemma3_converse_counterexample`, `lemma3_repaired_iff_of_compl_invariant`, `lemma3_repaired_iff_of_group`): every simple partial $M$-set is indecomposable; the converse fails in general (even for total actions) and holds whenever complements of invariant subsets are invariant (in particular for groups and unit-or-$\bot$ actions).

## Source-to-Module Mapping

| Source Section (`arXiv:2607.22946v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `ActionTables.lean` | `isoSetoid`, `IsActionTable`, `ofActionTable`, `actionEquivTable`, `conjTable` |
| Section 3 (Unique monoid of order 2) | `Monoids.lean`, `OrderTwoActions.lean` | `OrderTwoMonoid`, `orderTwoMonoid_classification`, `orderTwo_fin1_card`–`orderTwo_fin3_classes_card`, `orderTwo_no_simple_of_two_le_card` |
| Section 4.1 (Monoid $M_1$: $\mathbb{Z}_2$ with zero) | `Monoids.lean`, `M1M2Actions.lean` | `MonoidM1`, `m1SwapBot2Action`, `m1_fin1_card`–`m1_fin3_classes_card` |
| Section 4.2 (Monoid $M_2$: idempotent and zero) | `Monoids.lean`, `M1M2Actions.lean` | `MonoidM2`, `m2_fin1_card`–`m2_fin3_classes_card` |
| Section 4.3 (Monoid $M_3$: $ab = a, ba = b$) | `Monoids.lean`, `M3M4Actions.lean` | `MonoidM3`, `monoidM3OpMulEquivM4`, `m3Simple2Action`, `m3_fin1_card`–`m3_fin3_classes_card` |
| Section 4.4 (Monoid $M_4$: $ab = b, ba = a$) | `Monoids.lean`, `M3M4Actions.lean` | `MonoidM4`, `m4OmittedMixed2Action`, `m4_fin1_card`–`m4_fin3_classes_card` |
| Section 4.5 (Monoid $M_5$: $a^2 = b$, $b$ absorbing) | `Monoids.lean`, `M5M6Actions.lean` | `MonoidM5`, `m5OmittedPartial2Action`, `m5_fin1_card`–`m5_fin3_classes_card` |
| Section 4.6 (Monoid $M_6$: $\{1\} \sqcup \mathbb{Z}_2$) | `Monoids.lean`, `M5M6Actions.lean` | `MonoidM6`, `m6Simple2Action`, `m6_fin1_card`–`m6_fin3_classes_card` |
| Section 4.7 (Global summary) | `GeneralResults.lean` | `order_three_global_summary_counts` |
| Section 5 (General results) | `GeneralResults.lean` | `lemma1_natCard_le_of_isSimple`, `lemma2_subaction_isTotal`, `lemma3_isSimple_imp_isIndecomposable`, `lemma3_repaired_iff_of_compl_invariant` |
| Root umbrella | `Papers/arxiv_2607_22946.lean` | Re-exports all eight modules |
