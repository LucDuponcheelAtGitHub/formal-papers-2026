# Maximal Subgroups of Homeomorphism Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Maximal subgroups of homeomorphism groups** by S. Bardyla, L. Elliott,
and Y. Péresse (`arXiv:2608.28211v1`).

## Formalization Notes

The mathematical results and proofs of `arXiv:2608.28211v1` hold unconditionally on all intended
infinite spaces ($\mathbb{Q}$, $\mathbb{N}^{\mathbb{N}}$, $2^{\mathbb{N}}$, $\mathbb{N} \times
2^{\mathbb{N}}$, $\omega^2$, and $\mathbb{S}$). We record one formalization note on the general
permutation-group statements in Section 5 regarding finite-set boundary cases of the tuple-wise
definition of multiple transitivity.

### 1. Implicit Cardinality Bounds in Section 5 (`Moieties.tex`, lines 669–704)

- **Source location**: `arXiv:2608.28211v1`, Section 5 (`Moieties.tex`, unnumbered
  definition at lines 669–671, Theorem 5.3 at lines 674–682, and Lemma 5.4 at lines 684–704).
- **Note**: Lines 669–671 define a subgroup $G \le \mathrm{Sym}(X)$ to be
  *$n$-transitive* if every pair of $n$-tuples of pairwise distinct elements of $X$ is related by
  an element of $G$, and *highly transitive* if $G$ is $n$-transitive for every $n \in \mathbb{N}$,
  without explicitly stating the standard degree lower bound $|X| \ge n$ (which forces $|X| \ge 2$
  for $2$-transitive actions and $X$ infinite for highly transitive actions). Under the literal
  universal quantifier over distinct $n$-tuples:
  1. In **Lemma 5.4**, if $X = \{0, 1, 2\}$ (`Fin 3`, $|X| = 3$) and
     $G = \mathrm{Sym}(\mathrm{Fin}\,3) \cong S_3$, the distinct-$n$-tuple quantifier holds
     vacuously for all $n \ge 4$, so $G$ satisfies the literal definition of high transitivity;
     however, $S_3$ (equipped with the discrete subspace topology from $\mathrm{Sym}(\mathrm{Fin}\,3)$)
     has $4 \neq 3$ open maximal subgroups (the three point stabilizers together with the
     alternating subgroup $A_3$ of index $2$). Line 694 of the proof in `arXiv:2608.28211v1`
     explicitly uses the infinite-cardinal identity $|\mathcal{P}_{\mathrm{fin}}(X)| = |X|$,
     reflecting the intended hypothesis that $X$ is infinite.
  2. In **Theorem 5.3**, if $|X| = 1$ (`Fin 1`) and
     $G = \mathrm{Sym}(\mathrm{Fin}\,1)$, the distinct-pair quantifier for $2$-transitivity holds
     vacuously while the point stabilizer $G_x = G$ is not a proper subgroup.
- **Lean counterexamples**:
  - `Papers.arxiv_2608_28211.Equiv.Perm.card_open_maximalSubgroups_top_fin_three`
    (`Papers/arxiv_2608_28211/HighlyTransitive.lean`): proves that
    `(⊤ : Subgroup (Equiv.Perm (Fin 3)))` satisfies
    `Papers.arxiv_2608_28211.Equiv.Perm.IsHighlyTransitive`, whereas its set of open maximal
    subgroups has cardinality `4 ≠ #(Fin 3)`.
  - `Papers.arxiv_2608_28211.Equiv.Perm.not_isCoatom_stabilizer_top_fin_one`
    (`Papers/arxiv_2608_28211/HighlyTransitive.lean`): proves that
    `(⊤ : Subgroup (Equiv.Perm (Fin 1)))` satisfies
    `Papers.arxiv_2608_28211.Equiv.Perm.IsNTransitive ... 2`, whereas the point stabilizer at
    `0 : Fin 1` is not maximal (`¬ IsCoatom ...`).
- **Amended statements**:
  - `Papers.arxiv_2608_28211.Equiv.Perm.isCoatom_stabilizer_of_isNTransitive_two` makes
    `[Nontrivial X]` ($|X| \ge 2$) explicit on Theorem 5.3.
  - `Papers.arxiv_2608_28211.Equiv.Perm.card_open_maximalSubgroups_eq_of_isHighlyTransitive` makes
    `[Infinite X]` explicit on Lemma 5.4 (which holds automatically in its applications to
    $\mathbb{Q}$ and $\mathbb{N}^{\mathbb{N}}$).

## Source & Attribution

- **Title**: *Maximal subgroups of homeomorphism groups*
- **Authors**: S. Bardyla, L. Elliott, and Y. Péresse
- **Source preprint**: `arXiv:2608.28211v1` — https://arxiv.org/abs/2608.28211
- **Copyright**: Copyright © 2026 S. Bardyla, L. Elliott, and Y. Péresse (retained under the
  source license).
- **Source license**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of warranties**: Provided subject to the disclaimer of warranties and limitation of
  liability in Section 5 of CC BY 4.0 (without warranties of any kind).
- **Adaptation notice**: The Lean 4 modules in `Papers/arxiv_2608_28211/` and this `README.md`
  constitute an AI-generated formalization adapted from the `arXiv:2608.28211v1` preprint.
- **Non-endorsement**: Attribution of the source work does not imply any endorsement of this
  adaptation by the original authors or licensor.

## Mathematical Scope

Every definition, concrete example, lemma, proposition, theorem, and corollary in
`arXiv:2608.28211v1` is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`), with zero `sorry`s and zero external axioms (all work
declarations live in `namespace Papers.arxiv_2608_28211`):

1. **Topological moieties, homeoclastic spaces, and TM ultrafilters**:
   - Topological moieties (`TopologicalSpace.IsTopologicalMoiety`), homeoclastic spaces
     (`TopologicalSpace.IsHomeoclastic`), $\kappa$-homeoclastic spaces
     (`TopologicalSpace.IsKappaHomeoclastic`), topological moiety filters (`TopologicalSpace.TMFilter`),
     and topological moiety ultrafilters (`TopologicalSpace.TMUltrafilter`).
   - Transitivity of topological moieties, equivalence between TM ultrafilters and maximal TM
     filters, the $2^{2^\kappa}$ lower bound on TM ultrafilters on any $\kappa$-homeoclastic space,
     and the product criterion establishing that $\kappa \times X$ is $\kappa$-homeoclastic for
     discrete infinite $\kappa$.
2. **Full emulation and the $2^{2^\kappa}$ maximal-subgroup counting theorem**:
   - Full group actions (`MulAction.ActsFully`), emulation (`MulAction.EmulatesHomeo`), full
     emulation (`MulAction.FullyEmulatesHomeo`), supported subgroups $G_A$
     (`MulAction.supportedSubgroup`), inheritance of full emulation by $G_U$ on a topological
     moiety $U$, and three-moiety generation $\langle G_{A \cup B}, G_{B \cup C} \rangle = G$.
   - Maximality and injectivity of TM-ultrafilter stabilizers $G_{\mathcal{F}}$, yielding at least
     $2^{2^\kappa}$ maximal subgroups whenever $G$ fully emulates $\mathrm{Homeo}(X)$ on a
     $\kappa$-homeoclastic space $X$, and exactly $2^{2^\kappa}$ maximal subgroups when $X$ has a
     basis of cardinality $\kappa$ and the action kernel has cardinality at most $2^\kappa$
     (Theorem 2.9).
3. **Concrete spaces and proper full-emulation subgroups**:
   - Proofs that infinite discrete spaces are $|X|$-homeoclastic; $\mathbb{Q}$, the Baire space
     $\mathbb{N}^{\mathbb{N}}$, $\mathbb{N} \times 2^{\mathbb{N}}$, the ordinal $\omega^2$ under
     its order topology, and the Sorgenfrey line $\mathbb{S}$ are $\aleph_0$-homeoclastic; and the
     Cantor space $2^{\mathbb{N}}$ is homeoclastic but not $\aleph_0$-homeoclastic (Example 2.4).
   - Proper subgroups $G_1 < \mathrm{Homeo}(2^{\mathbb{N}})$ (Thompson's group $V$),
     $G_2 < \mathrm{Homeo}(\mathbb{N}^{\mathbb{N}})$, and $G_3 < \mathrm{Homeo}(\mathbb{Q})$ that
     fully emulate the ambient homeomorphism groups (Example 2.8).
   - Exact count $2^{\mathfrak{c}}$ of maximal subgroups for $\mathrm{Sym}(\mathbb{N}) \cong
     \mathrm{Homeo}(\mathbb{N})$, $\mathrm{Homeo}(\mathbb{Q})$,
     $\mathrm{Homeo}(\mathbb{N}^{\mathbb{N}})$, $\mathrm{Homeo}(\mathbb{N} \times 2^{\mathbb{N}})$,
     $\mathrm{Homeo}(\omega^2)$, and $\mathrm{Homeo}(\mathbb{S})$ (Corollary 2.10), together with
     the isomorphism $\mathrm{Stab}_{\mathrm{Homeo}(2^{\mathbb{N}})}(x) \cong
     \mathrm{Homeo}(\mathbb{N} \times 2^{\mathbb{N}})$ and $2^{\mathfrak{c}}$ subgroups of
     $\mathrm{Homeo}(2^{\mathbb{N}})$ generating $\mathrm{Homeo}(2^{\mathbb{N}})$ with two extra
     elements.
4. **Topologized homeomorphism groups and finite clopen partitions**:
   - Closed maximality of finite clopen partition stabilizers $\mathrm{Stab}(P)$ in
     $\mathrm{Homeo}(\mathbb{Q})$ under the pointwise topology (Theorem 5.1).
   - Maximality of point stabilizers in $2$-transitive permutation groups (Theorem 5.3) and exact
     count $|X|$ of open maximal subgroups for highly transitive subgroups $G \le \mathrm{Sym}(X)$
     on infinite sets $X$ (Lemma 5.4), yielding $\mathfrak{c}$ open maximal subgroups of
     $\mathrm{Homeo}(\mathbb{N}^{\mathbb{N}})$ and the $(\aleph_0, \mathfrak{c}, 2^{\mathfrak{c}})$
     open, closed, and total maximal subgroup counts for $\mathrm{Homeo}(\mathbb{Q})$ under the
     pointwise topology (Theorem 2.12).
   - Openness of $\{h \in \mathrm{Homeo}(\mathbb{Q}) : h(U) = V\}$ for clopen $U, V \subseteq
     \mathbb{Q}$, non-separability, at least $\mathfrak{c}$ open maximal subgroups, and exactly
     $2^{\mathfrak{c}}$ closed maximal subgroups for $\mathrm{Homeo}(\mathbb{Q})$ under any group
     topology making the evaluation map $\mathbb{Q} \times \mathrm{Homeo}(\mathbb{Q}) \to \mathbb{Q}$
     continuous (Theorem 2.13).

## Section-to-Module Mapping

All declarations listed below are in `namespace Papers.arxiv_2608_28211`.

| Paper section (`Moieties.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2 Defs 2.1–2.3, Ex. 2.4(i) & §3 Lemmas 3.1, 3.3, 3.4, Prop. 3.5 | `Papers.arxiv_2608_28211.Homeoclastic` | `TopologicalSpace.IsTopologicalMoiety`, `TopologicalSpace.IsHomeoclastic`, `TopologicalSpace.IsKappaHomeoclastic`, `TopologicalSpace.TMFilter`, `TopologicalSpace.TMUltrafilter`, `TopologicalSpace.two_pow_two_pow_le_card_tmUltrafilter`, `TopologicalSpace.isKappaHomeoclastic_prod_of_discrete` |
| §2 Defs 2.5–2.7, Thm. 2.9, §3 Lemma 3.2 & §4 Defs 4.1, 4.5, Prop. 4.2, Lemmas 4.3, 4.4, Thm. 4.6 | `Papers.arxiv_2608_28211.FullEmulation` | `MulAction.ActsFully`, `MulAction.EmulatesHomeo`, `MulAction.FullyEmulatesHomeo`, `MulAction.supportedSubgroup`, `MulAction.FullyEmulatesHomeo.supportedSubgroup_sup_eq_top`, `MulAction.FullyEmulatesHomeo.isCoatom_tmUltrafilterStabilizer`, `MulAction.FullyEmulatesHomeo.card_maximalSubgroups_eq_two_pow_two_pow` |
| §2 Ex. 2.4(ii)–(vii) & punctured Cantor space | `Papers.arxiv_2608_28211.ClopenSpaces` | `Rat.isKappaHomeoclastic_aleph0`, `PiNat.isKappaHomeoclastic_aleph0_baire`, `PiNat.isHomeoclastic_cantor`, `PiNat.not_isKappaHomeoclastic_cantor`, `PiNat.isKappaHomeoclastic_aleph0_nat_prod_cantor`, `PiNat.puncturedCantorHomeomorph`, `Ordinal.isKappaHomeoclastic_aleph0_iio_omega0_sq`, `TopologicalSpace.SorgenfreyLine.isKappaHomeoclastic_aleph0` |
| §2 pointwise topology & §5 Def. 5.2, Thm. 5.3, Lemma 5.4 | `Papers.arxiv_2608_28211.HighlyTransitive` | `Equiv.Perm.IsNTransitive`, `Equiv.Perm.IsHighlyTransitive`, `Equiv.Perm.isCoatom_stabilizer_of_isNTransitive_two`, `Equiv.Perm.card_open_maximalSubgroups_eq_of_isHighlyTransitive`, `Homeomorph.pointwiseTopology` |
| §2 Ex. 2.8, Cor. 2.10 & Cantor point stabilizers | `Papers.arxiv_2608_28211.EmulationExamples` | `Homeomorph.cantorPrefixSubgroup`, `Homeomorph.bairePrefixSubgroup`, `Homeomorph.ratLocalOrderIsoSubgroup`, `Equiv.Perm.card_maximalSubgroups_nat`, `Homeomorph.card_maximalSubgroups_rat`, `Homeomorph.card_maximalSubgroups_baire`, `Homeomorph.card_maximalSubgroups_nat_prod_cantor`, `Homeomorph.card_maximalSubgroups_iio_omega0_sq`, `Homeomorph.card_maximalSubgroups_sorgenfreyLine`, `Homeomorph.cantorPointStabilizerMulEquiv` |
| Abstract, §1, §2 Thms. 2.12–2.13 & §5 Thm. 5.1 | `Papers.arxiv_2608_28211.PartitionStabilizer` | `Homeomorph.partitionStabilizer`, `Homeomorph.isCoatom_and_isClosed_partitionStabilizer_rat`, `Homeomorph.card_open_maximalSubgroups_baire_pointwiseTopology`, `Homeomorph.rat_maximalSubgroups_pointwiseTopology_breakdown`, `Homeomorph.isOpen_image_eq_of_continuous_eval`, `Homeomorph.rat_maximalSubgroups_of_continuous_eval` |
