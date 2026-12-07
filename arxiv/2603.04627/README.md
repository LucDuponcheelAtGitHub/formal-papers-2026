# Completeness of Topological Spaces: An Induction-Free Review

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Earnest Akofor, *Completeness of topological spaces: An induction-free review* (`arXiv:2603.04627v1`).

## Source & Attribution

- **Title**: *Completeness of topological spaces: An induction-free review*
- **Author(s)**: Earnest Akofor
- **Copyright**: Copyright © 2026 Earnest Akofor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.04627 (`arXiv:2603.04627v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and remarks from Sections 2–6 of `Completeness.tex` (`arXiv:2603.04627v1`) are formalized in `namespace Papers.arxiv_2603_04627`. Section 7 consists solely of open research questions rather than proved claims. Several claims in `arXiv:2603.04627v1` fail as literally stated (for example, local symmetry forces every cover member of a graded base to be clopen, so standard uniform bases on connected spaces like $\mathbb{R}$ are not `lsb`, and several general `lsb`-space theorems require partition graded bases or countable refinement). In every such case, this formalization proves both a concrete counterexample on canonical carriers and the sharp repaired theorem establishing the intended result and all downstream consequences (detailed under `## Formalization Notes` below).

## Module Map

- [`Papers/arxiv_2603_04627.lean`](Papers/arxiv_2603_04627/): Umbrella module re-exporting all 10 leaf modules.
- [`Prelims.lean`](Papers/arxiv_2603_04627/Prelims.lean): Section 2 and Section 3 net preliminaries — bundled Moore–Smith nets (`DirectedNet`), $u$-structures (`BaseSpace.UStructure`), abstract net-approach spaces (`BaseSpace.NetApproachSpace`), net-convergence and NAC spaces (`BaseSpace.NetConvergenceSpace`, `BaseSpace.NACSpace`), and graded base spaces (`BaseSpace.GradedBase`).
- [`Approach.lean`](Papers/arxiv_2603_04627/Approach.lean): Section 3 — concrete net-approach, symmetry classes (`IsLocallySymmetric`, `IsCauchySymmetric`, `IsSymmetric`, `IsPartitionBase`), the clopen base theorem, Hausdorffization, uniform-space equivalence-entourage bases, compactness and precompactness (Theorem 3.14, Theorem 3.17), basic subspace results (Remark 3.19), Baire's theorem (Theorem 3.20), concrete instantiations, and counterexamples.
- [`Completion.lean`](Papers/arxiv_2603_04627/Completion.lean): Section 4 — marginal convergence (Lemma 4.1), net-approach and NAC structures on `lsb`-spaces (Theorem 4.2), tail exclusion (Lemma 4.3, Corollary 4.4, Corollary 4.5), derived and net filters (Lemma 4.6, Lemma 4.7), uniform extension (Lemma 4.8, Theorem 4.9, Lemma 4.10), base-space isomorphisms and completion uniqueness/existence (Definition 4.11, Theorem 4.12, `PartitionCompletion`), and induced Cauchy structures (Definition 4.14, Theorem 4.15).
- [`ProductSpaces.lean`](Papers/arxiv_2603_04627/ProductSpaces.lean): Section 5 (associated product base spaces, product $u$-spaces, Lemma 5.6, Theorem 5.7) — product cylinders, finite-list product graded bases (`prodGradedBase`) vs. box-tuple counterexamples (`boxGradeProdGradedBase`), product $u$-structures, pointwise approach/Cauchyness, product completeness, product completions, and ultrafilter-based product precompactness.
- [`FunctionTopologies.lean`](Papers/arxiv_2603_04627/FunctionTopologies.lean): Remark 3.6 and Section 5 (topologies of uniform convergence) — net characterizations of closedness/compactness/continuity, $\mathcal{Z}$-uniform convergence topologies (`homUniformOnTopology`), box-type comparison, and the special cases $\tau_{uc}$, $\tau_p$, $\tau_{cc}$, and $\tau_{c_p c}$.
- [`SetOpenTopologies.lean`](Papers/arxiv_2603_04627/SetOpenTopologies.lean): Section 5 (set-open and uniform convergence topologies, ball-topology remark (1), and the topology-comparison question) — set-open topologies, ball-like $u$-space topologies, and comparisons between set-open and uniform convergence topologies (including $\tau_{cc} = \tau_{co}$ on $C(Y, X)$).
- [`FunctionBases.lean`](Papers/arxiv_2603_04627/FunctionBases.lean): Section 5 (ball-topology remark (2), Lemma 5.8, Corollary 5.9) — function-space graded bases (`homUniformGradedBase`, `homUniformOnGradedBase`) and pointwise evaluation lemmas.
- [`FunctionCompleteness.lean`](Papers/arxiv_2603_04627/FunctionCompleteness.lean): Section 5 (Theorem 5.10) — completeness of $(X^Y, \tau_{uc})$ and $(X^Y, \tau_{uc|_{\mathcal{Z}}})$ for complete partition graded bases, constant-map converse, and the `natBoolOverlapBase` counterexample for general complete Hausdorff `lsb`-spaces.
- [`FunctionSpaces.lean`](Papers/arxiv_2603_04627/FunctionSpaces.lean): Section 5 (Lemma 5.11, Theorem 5.12, Remark 5.13) — bi-net evaluation lemmas, continuous and uniform limit theorems, compact-convergence extension on locally compact domains, and the pointwise-limit counterexample on `OnePoint ℕ → Bool`.
- [`Integration.lean`](Papers/arxiv_2603_04627/Integration.lean): Section 6 (topological modules and general measure/integration) — topological groups, rings, and modules, graded-base obstructions on connected $T_0$ topological $\mathbb{R}$-modules, profinite `sb`-module models ($\mathbb{N} \to \mathbb{Z}/p\mathbb{Z}$), module-valued measures, tagged measurable partitions, Riemann sum nets, module-valued integrals, uniqueness/Cauchyness equivalence, and concrete integration witnesses.

## Formalization Notes

The following compiled claims in `Completeness.tex` (`arXiv:2603.04627v1`) do not hold as literally stated under all standing hypotheses; each item below records the proved standard-Lean-axioms counterexample and sharp repair in `Papers/arxiv_2603_04627/`.

### Section 2 (Preliminary Observations and Net-Approach Structures)

1. **Uniform space as a $u$-space via $u = \mathrm{id}_{X \times X}$ (Definition 2.1 item (iii), `Completeness.tex:231`, `arXiv:2603.04627v1`).**
   Taking $Z = X \times X$ with the product topology and $u = \mathrm{id}_{X \times X}$ makes $u$-Cauchyness equivalent to net convergence (`Papers.arxiv_2603_04627.BaseSpace.isUCauchy_uniformUStructure_iff`) rather than uniform Cauchyness; in particular, a non-convergent Cauchy sequence in $(0, 1) \subset \mathbb{R}$ is not $u$-Cauchy. Moreover, $\mathcal{U}$ contains non-open entourages, though restricting to open entourages induces the same uniform topology.
   - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.exists_cauchy_not_isUCauchy_uniformUStructure_Ioo`.
   - *Repair*: `Papers.arxiv_2603_04627.BaseSpace.isUSpace_uniformUStructure` and `Papers.arxiv_2603_04627.BaseSpace.isUSpace_uniformUStructure_open`.

### Section 3 (Concrete Net-Approach and Completeness in Base Spaces)

2. **Derived-net vs. filter-net Cauchy filters (Definition 3.3, `Completeness.tex:354`, footnote 15, `arXiv:2603.04627v1`).**
   Every filter whose associated net $w_{\mathcal{F}}$ is Cauchy has all derived nets Cauchy, but the converse fails: on discrete $\mathrm{Bool}$, the filter $\top = \{\mathrm{univ}\}$ has all derived nets constant (hence Cauchy) while $w_{\top}$ is not Cauchy.
   - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.GradedBase.exists_isDerivedNetCauchy_not_isFilterNetCauchy`.
   - *Repair*: `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsFilterNetCauchy.isDerivedNetCauchy`.

3. **Hausdorffization of a general base space (`Completeness.tex:381`, footnote 17, `arXiv:2603.04627v1`).**
   Quotienting a general base space $X$ by mutual point-approach $x \sim y$ produces a $T_0$ space, which is Hausdorff if and only if $X$ is preregular ($R_1$). On the Sierpinski base space, the quotient is not Hausdorff.
   - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.not_t2Space_hausdorffization_sierpinski`.
   - *Repair*: `Papers.arxiv_2603_04627.BaseSpace.GradedBase.t2Space_hausdorffization_iff` and `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.t2Space_hausdorffization` (every `lsb`-space is regular, hence $R_1$, so its Hausdorffization is Hausdorff).

4. **Standard uniform base space and local symmetry (Definition 3.9 footnote 18, `Completeness.tex:399`, and Proposition 3.13 (i), `Completeness.tex:433–442`, `arXiv:2603.04627v1`).**
   In any `lsb`-space, every cover member $s \in \mathcal{B}_\varepsilon$ must be clopen (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.isClopen_of_mem_cover`). Consequently, the standard uniform graded base of $\mathbb{R}$ is not locally symmetric, because $(-1, 1)$ is open and not closed.
   - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.not_isLocallySymmetric_standardUniformGradedBase_real`.
   - *Repair*: Every uniform space admitting a basis of equivalence-relation entourages carries a canonical partition graded base (hence `sb`, `csb`, and `lsb`) via `Papers.arxiv_2603_04627.BaseSpace.equivEntourageGradedBase` and `Papers.arxiv_2603_04627.BaseSpace.isPartitionBase_equivEntourageGradedBase`; strict containment `csb ⊂ lsb` is witnessed by `Papers.arxiv_2603_04627.BaseSpace.natParityGradedBase` (`Papers.arxiv_2603_04627.BaseSpace.isLocallySymmetric_natParityGradedBase` and `Papers.arxiv_2603_04627.BaseSpace.not_isCauchySymmetric_natParityGradedBase`).

5. **Codomain symmetry in Theorem 3.14 (ii) (`Completeness.tex:444–451`, `arXiv:2603.04627v1`).**
   A continuous map from a compact `sb`-space need not be uniform into an arbitrary (non-`lsb`) base space: mapping `OnePoint ℕ` continuously to the Sierpinski base space fails to preserve net-approach.
   - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.exists_continuous_not_isUniformMap_compact_sb`.
   - *Repair*: When the codomain is an `lsb`-space, every continuous map from a compact base space is uniform (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.isUniformMap_of_compact_sb`, `Papers.arxiv_2603_04627.BaseSpace.GradedBase.isUniformMap_of_compactSpace`, and `Papers.arxiv_2603_04627.BaseSpace.GradedBase.isUniformOn_compact`).

6. **Remark 3.19 items (1), (3), and (4) (`Completeness.tex:472–480`, `arXiv:2603.04627v1`).**
   - *(1) Local compactness $\Rightarrow$ local completeness*: Requires the graded base $\mathcal{B}$ to be a topological basis (`B.IsBasis`), not merely a subbase; on discrete $\mathbb{N}$, the subbase `natSubbaseNoBasis` is locally symmetric and locally compact yet not locally complete.
     - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.not_isLocallyComplete_natSubbaseNoBasis`.
     - *Repair*: `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.isLocallyComplete_of_locallyCompactSpace`.
   - *(3) Completeness of discrete `lsb`-spaces*: A discrete `lsb`-space need not be complete when singletons are spread across different grades: `natCofiniteGradedBase` is a discrete partition `sb`-space that is not complete.
     - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.not_isComplete_natCofiniteGradedBase`.
     - *Repair*: Completeness holds whenever all singletons belong to a single grade `B.cover ε` (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.isComplete_of_discreteTopology_of_exists_singleton_mem_cover`).
   - *(4) Complete subspaces are closed*: Requires the ambient `lsb`-space to be Hausdorff (`T2Space`); in indiscrete $\mathrm{Bool}$, the singleton `{\mathrm{true}}` is complete yet not closed.
     - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.exists_complete_not_isClosed_indiscrete`.
     - *Repair*: `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.isClosed_of_isComplete_restrict`.

7. **Baire's theorem (Theorem 3.20, `Completeness.tex:482–497`, `arXiv:2603.04627v1`).**
   A locally complete regular Hausdorff `lsb`-space (even a complete, locally complete, symmetric partition basis space) need not be a Baire space: $\mathbb{Q}$ equipped with the graded base of all clopen partitions of $\mathbb{Q}$ (`ratPartitionGradedBase`) satisfies all stated hypotheses yet is a countable union of nowhere dense singletons. The proof step asserting that nested complete sets $C(x_n) \downarrow \emptyset$ yield a Cauchy sequence $\{x_n\}$ fails without a countable star-refining sequence of grades.
   - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.ratPartitionGradedBase_complete_not_baireSpace`.
   - *Repair*: Baire's theorem holds for every locally compact `lsb`-space (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.baireSpace_of_locallyCompactSpace`, `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.not_iUnion_eq_univ_of_locallyCompact`) and for every locally complete Hausdorff `lsb`-space admitting a countable star-refinement `e : ℕ → E` (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.baireSpace_of_isLocallyComplete_of_countable_refinement`, `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.not_iUnion_eq_univ_of_isLocallyComplete`).

### Section 4 (Completion of Base Spaces)

8. **Marginal convergence and net-approach axioms (Lemma 4.1 and Theorem 4.2, `Completeness.tex:503–536`, `arXiv:2603.04627v1`).**
   Marginal convergence fails to preserve net-approach on general (non-`lsb`) base spaces: on `sierpinskiGradedBase`, approaching bi-nets can have marginal limits that fail to approach each other.
   - *Counterexample*: `Papers.arxiv_2603_04627.exists_not_approaches_of_bi_marginal_sierpinski`.
   - *Repair*: Both results hold unconditionally for all `lsb`-spaces (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.approaches_of_bi_marginal`, `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.toNetApproachSpace`, and `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsLocallySymmetric.toNACSpace`).

9. **Derived filter vs. eventuality (net) filter (Lemma 4.6 and the net-filter footnote in Theorem 4.15, `Completeness.tex:553–558, 647`, `arXiv:2603.04627v1`).**
   Using the open-generated derived filter $\mathcal{F}_u = \mathcal{F}_u^\tau$ fails subnet matching and filter representation (a derived net of $\mathcal{F}_u$ need not have derived filter equal to $\mathcal{F}_{u \circ \phi}$ for any subnet) and fails $\mathcal{F}_v \subseteq \mathcal{F}_u$ for $u \rightarrowtail v$ even for Cauchy nets on Cantor space $2^{\mathbb{N}}$.
   - *Counterexamples*: `Papers.arxiv_2603_04627.BaseSpace.exists_derivedNet_derivedFilter_ne_forall_subnet` and `Papers.arxiv_2603_04627.BaseSpace.cantor_approaches_not_derivedFilter_le`.
   - *Repair*: The full eventuality filter `DirectedNet.netFilter` satisfies exact subnet matching (`Papers.arxiv_2603_04627.BaseSpace.exists_isSubnetOf_netFilter_eq`), while the sound inclusions for both `derivedFilter` and `netFilter` are proved in `Papers.arxiv_2603_04627.BaseSpace.derivedFilter_le_of_isDerivedNet`, `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsCauchy.approaches_of_derivedFilter_le`, and `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsCauchy.approaches_of_netFilter_le`.

10. **Completion existence for general Hausdorff `lsb`-spaces (Theorem 4.12 and Corollary 4.13, `Completeness.tex:595–627`, `arXiv:2603.04627v1`).**
    A general Hausdorff `lsb`-space (even a precompact basis `lsb`-space) need not admit any uniform embedding into a complete Hausdorff `lsb`-space: `natParityGradedBase` has no uniform completion.
    - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.natParityGradedBase_no_uniform_completion`.
    - *Repair*: Uniqueness of completions up to base-space isomorphism holds for all Hausdorff `lsb`-spaces (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.unique_completion_of_isLocallySymmetric`), while existence, the universal property, and the precompactness–compact-completion equivalence hold for all Hausdorff partition graded base spaces (`Papers.arxiv_2603_04627.BaseSpace.PartitionCompletion`, `Papers.arxiv_2603_04627.BaseSpace.isCompletion_toPartitionCompletion`, `Papers.arxiv_2603_04627.BaseSpace.existsUnique_lift_partitionCompletion`, and `Papers.arxiv_2603_04627.BaseSpace.isPrecompact_iff_compactSpace_partitionCompletion`).

11. **Cauchy-space axiom (2) for `IsDerivedNetCauchy` (Theorem 4.15, `Completeness.tex:638–653`, `arXiv:2603.04627v1`).**
    With derived-net Cauchyness (`IsDerivedNetCauchy`), a refinement of a Cauchy filter need not be Cauchy, violating Axiom (2) of Definition 4.14 even on discrete partition base spaces.
    - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.exists_isDerivedNetCauchy_not_ax2_partitionBase`.
    - *Repair*: Using filter-net Cauchyness (`IsFilterNetCauchy`), every `csb`-space carries a canonical Cauchy structure inducing its topology and matching completeness (`Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsCauchySymmetric.toCauchyStructure`, `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsCauchySymmetric.inducesTopology_toCauchyStructure`, and `Papers.arxiv_2603_04627.BaseSpace.GradedBase.IsCauchySymmetric.isComplete_iff_cauchyStructure_complete`).

### Section 5 (Product and Function Base Spaces)

12. **Box-tuple grading of product base spaces (Section 5 product base construction and Lemma 5.6, `Completeness.tex:718–720, 773–782`, `arXiv:2603.04627v1`).**
    Grading the product base $\mathcal{B}_p$ by full tuples $\varepsilon \in \prod_{y \in Y} \mathcal{E}_y$ (`boxGradeProdGradedBase`) places cylinders $[y, O_y]_p$ for all coordinates $y \in Y$ in the same homogeneous cover $\mathcal{B}_{p, \varepsilon}$. For finite $Y$ this preserves local symmetry and satisfies Lemma 5.6 (`Papers.arxiv_2603_04627.BaseSpace.isLocallySymmetric_boxGradeProdGradedBase_of_finite`, `Papers.arxiv_2603_04627.BaseSpace.boxGradeProdGradedBase_approaches_iff_of_finite`), but for infinite $Y$ (such as $\mathbb{N} \to \mathrm{Bool}$) it fails local symmetry and refutes the backward direction of Lemma 5.6.
    - *Counterexamples*: `Papers.arxiv_2603_04627.BaseSpace.not_isLocallySymmetric_boxGradeProdGradedBase_cantor` and `Papers.arxiv_2603_04627.BaseSpace.exists_pointwise_approaches_not_boxGradeProdGradedBase_approaches`.
    - *Repair*: Grading the product base by finite lists of coordinate grades (`Papers.arxiv_2603_04627.BaseSpace.prodGradedBase`) preserves local symmetry and partition structure and proves Lemma 5.6 and Theorem 5.7 (i)–(iv) unconditionally (`Papers.arxiv_2603_04627.BaseSpace.prodGradedBase_approaches_iff`, `Papers.arxiv_2603_04627.BaseSpace.prodGradedBase_isCauchy_iff`, `Papers.arxiv_2603_04627.BaseSpace.prodGradedBase_isComplete_iff`, `Papers.arxiv_2603_04627.BaseSpace.prodGradedBase_isCompletion_piMap`, and `Papers.arxiv_2603_04627.BaseSpace.prodGradedBase_isPrecompact_iff`, the last proved via the ultrafilter characterization `GradedBase.isPrecompact_iff_ultrafilter` without assuming completion existence for general `lsb`-spaces).

13. **Subbase of $\tau_{uc|_{\mathcal{Z}}}$ (Section 5 definition of uniform convergence topologies, `Completeness.tex:666–669`, `arXiv:2603.04627v1`).**
    Allowing arbitrary open families $O \in \tau_X^Y$ in the subbase $[Z, O]_{uc|_{\mathcal{Z}}}$ generates a box-type topology (`boxUniformOnTopology`) strictly finer than the topology whose closed sets are the $\mathcal{Z}$-uniformly closed subsets.
    - *Counterexamples*: `Papers.arxiv_2603_04627.BaseSpace.exists_isClosed_boxUniform_not_isUniformlyClosed_cantor` and `Papers.arxiv_2603_04627.BaseSpace.boxUniformOnTopology_ne_homUniformTopology_cantor`.
    - *Repair*: Restricting $O$ to homogeneous grade-$\varepsilon$ families in $\mathcal{B}_{X, \varepsilon}$ (`Papers.arxiv_2603_04627.BaseSpace.homUniformOnSubbase`, `Papers.arxiv_2603_04627.BaseSpace.homUniformOnTopology`) yields exact equivalence with $\mathcal{Z}$-uniform convergence and $\mathcal{Z}$-uniformly closed sets (`Papers.arxiv_2603_04627.BaseSpace.tendsto_homUniformOnTopology_iff`, `Papers.arxiv_2603_04627.BaseSpace.isClosed_homUniformOnTopology_iff`).

14. **Inclusion $\tau_{\mathcal{Z} o} \subseteq \tau_{uc|_{\mathcal{Z}}}$ (Section 5 definition of uniform convergence topologies and topology-comparison question, `Completeness.tex:683, 705`, `arXiv:2603.04627v1`).**
    In the homogeneous uniform topology $\tau_{uc|_{\mathcal{Z}}}$, the inclusion $\tau_{\mathcal{Z} o} \subseteq \tau_{uc|_{\mathcal{Z}}}$ fails for infinite non-compact sets $Z$, even on continuous maps $C(\mathbb{N}, 2^{\mathbb{N}})$.
    - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.not_homUniformTopology_le_setOpenTopology_cantor`.
    - *Repair*: The inclusion holds unconditionally for `boxUniformOnTopology` (`Papers.arxiv_2603_04627.BaseSpace.boxUniformOnTopology_le_setOpenTopology`), for finite sets $Z$ (`Papers.arxiv_2603_04627.BaseSpace.homUniformOnTopology_le_setOpenTopology_of_finite`), and on $C(Y, X)$ for compact sets $Z$ into an `lsb`-space (`Papers.arxiv_2603_04627.BaseSpace.induced_homUniformOnTopology_le_setOpenTopology_of_isCompact`), giving $\tau_{cc} = \tau_{co}$ on $C(Y, X)$ for compact families into a partition/equivalence-entourage space (`Papers.arxiv_2603_04627.BaseSpace.induced_homCompactConvTopology_eq_compactOpen`).

15. **Function-space completeness and limit theorems (Theorem 5.10, Lemma 5.11, Theorem 5.12, and Remark 5.13, `Completeness.tex:821–884`, `arXiv:2603.04627v1`).**
    - *General `lsb`-target failure*: When $X$ is merely a complete Hausdorff `lsb`-space (`natBoolOverlapBase` on discrete $\mathbb{N} \times \mathrm{Bool}$), the uniform function base space $(X^{\mathbb{N}}, \tau_{uc}, \mathcal{B})$ fails both local symmetry and completeness.
      - *Counterexamples*: `Papers.arxiv_2603_04627.BaseSpace.not_isLocallySymmetric_homUniformGradedBase_natBoolOverlap` and `Papers.arxiv_2603_04627.BaseSpace.not_isComplete_homUniformGradedBase_natBoolOverlap`.
      - *Repair*: When $\mathcal{B}_X$ is a complete partition graded base (`BX.IsPartitionBase`), $(X^Y, \tau_{uc}, \mathcal{B})$ and $(X^Y, \tau_{uc|_{\mathcal{Z}}}, \mathcal{B})$ are complete partition graded base spaces (`Papers.arxiv_2603_04627.BaseSpace.isComplete_homUniformGradedBase`, `Papers.arxiv_2603_04627.BaseSpace.isComplete_homUniformOnGradedBase`, and for $Y \neq \emptyset$ the converse `Papers.arxiv_2603_04627.BaseSpace.isComplete_of_homUniformGradedBase` and equivalence `Papers.arxiv_2603_04627.BaseSpace.isComplete_iff_homUniformGradedBase`, while `Papers.arxiv_2603_04627.BaseSpace.isClosed_constRange_uniformSpaceFn` proves closedness of constant maps for Hausdorff $X$), and both Lemma 5.11 and Theorem 5.12 hold (`Papers.arxiv_2603_04627.BaseSpace.approaches_bi_eval_of_continuous`, `Papers.arxiv_2603_04627.BaseSpace.approaches_bi_eval_of_isUniformMap`, `Papers.arxiv_2603_04627.BaseSpace.isComplete_continuousFunctionsSet`, `Papers.arxiv_2603_04627.BaseSpace.isComplete_uniformFunctionsSet`).
    - *Remark 5.13 ($\tau \supseteq \tau_p$)*: Lemma 5.11 and Theorem 5.12 do not extend to arbitrary topologies $\tau \supseteq \tau_p$ such as $\tau_p$ itself: on `OnePoint ℕ → Bool`, a sequence of continuous uniform maps converges pointwise to a discontinuous non-uniform limit.
      - *Counterexample*: `Papers.arxiv_2603_04627.BaseSpace.exists_continuous_isUniformMap_tendsto_pi_not_continuous_onePointNat`.
      - *Repair*: They extend to compact convergence $\tau_{cc}$ on any locally compact domain (`Papers.arxiv_2603_04627.BaseSpace.continuous_of_tendstoUniformlyOnFamily_compact`, `Papers.arxiv_2603_04627.BaseSpace.isClosed_continuousCompactConvSet`, and `Papers.arxiv_2603_04627.BaseSpace.isComplete_continuousCompactConvSet`).

### Section 6 (Integration in Topological Modules)

16. **Directedness of tagged measurable partitions and alternative Riemann sum net (Section 6 general measure and integration, `Completeness.tex:912–926`, footnotes 26–27, `arXiv:2603.04627v1`).**
    - *Footnote 26*: For two partitions $\mathcal{P}, \mathcal{Q}$, the union $\mathcal{P} \cup \mathcal{Q}$ is generally not pairwise disjoint, and on $(\mathrm{Bool}, \bot)$ the refinement order requiring $F \subseteq F'$ fails to be directed.
      - *Counterexamples*: `Papers.arxiv_2603_04627.exists_taggedMeasurablePartition_union_not_pairwiseDisjoint` and `Papers.arxiv_2603_04627.not_isDirectedRel_taggedMeasurablePartition_bot_bool`.
      - *Repair*: `refines` is directed whenever $\Sigma$ separates points (`Papers.arxiv_2603_04627.isDirectedRel_taggedMeasurablePartition_refines`), and dropping tag inclusion (`partitionRefines`) is unconditionally directed (`Papers.arxiv_2603_04627.isDirectedRel_taggedMeasurablePartition_partitionRefines`).
    - *Footnote 27*: The alternative index set $I$ requires $\emptyset \notin \mathcal{P}$ so selection points $p(\Delta) \in \Delta$ exist, and ordering finite subsets of $\Sigma$ by inclusion sums over all nonempty measurable sets rather than a partition; on $(\mathrm{Bool}, \top)$, `altRiemannSumNet` of the constant function $1$ converges to $2 \cdot \mu(\mathrm{univ})$ rather than $\mu(\mathrm{univ})$.
      - *Counterexample*: `Papers.arxiv_2603_04627.tendsto_altRiemannSumNet_const_one_bool` and `Papers.arxiv_2603_04627.profiniteZMod2_boolMeasure_integral`.

17. **Connected topological $\mathbb{R}$-modules vs. `lsb`/`sb` topological modules (Section 6 general measure and integration, `Completeness.tex:903, 906`, `arXiv:2603.04627v1`).**
    Line 906 conflates `sb`-spaces with `lsb`-spaces (`$sb$-topological $R$-module (i.e., a topological $R$-module as a $lsb$-space)`). Moreover, because every cover member of an `lsb`-space is clopen, no connected nontrivial $T_0$ space—and in particular no nontrivial $T_0$ topological $\mathbb{R}$-module—admits an `lsb`-graded base.
    - *Counterexamples*: `Papers.arxiv_2603_04627.BaseSpace.GradedBase.not_isLocallySymmetric_of_connected_t0_nontrivial` and `Papers.arxiv_2603_04627.BaseSpace.GradedBase.not_isLocallySymmetric_realModule`.
    - *Non-vacuous models*: Discrete and profinite topological modules such as $\mathbb{N} \to \mathbb{Z}/p\mathbb{Z}$ carry complete Hausdorff partition (`sb`-space) graded bases (`Papers.arxiv_2603_04627.BaseSpace.profiniteZMod_sb_topologicalModule`) on which the integral theory is non-vacuously instantiated (`Papers.arxiv_2603_04627.profiniteZMod2_boolMeasure_integral`).
