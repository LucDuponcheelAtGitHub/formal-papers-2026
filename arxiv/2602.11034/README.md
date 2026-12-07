# Induced Dynamics and Quasifactors for Minimal Equicontinuous Actions on Stone Spaces (`arXiv:2602.11034`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Induced dynamics and quasifactors for minimal equicontinuous actions on Stone spaces* by María Isabel Cortez and Till Hauser.

## Source & Attribution

- **Title**: *Induced dynamics and quasifactors for minimal equicontinuous actions on Stone spaces*
- **Author(s)**: María Isabel Cortez, Till Hauser
- **Copyright**: Copyright © 2026 María Isabel Cortez, Till Hauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11034 (`arXiv:2602.11034v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, worked example, and remark in `main.tex` (`arXiv:2602.11034v1`) is formalized inside `namespace Papers.arxiv_2602_11034` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero unproved conjecture or external preprint hypotheses.

Two minor statement discrepancies discovered during formalization (`rem:fundamentalDomainsComposition` in Section 2.2 and `lem:normalSubgroupMinimalComponents` in Section 3.1) and one proof-notation typo (`lem:measureConstructionAndControl` in Section 5.1) are documented—together with verified counterexamples and sharp repairs—in [Formalization Notes](#formalization-notes). All downstream results in the paper hold unconditionally under standard Lean axioms.

## Shared Mathematical Carriers

Statements are formulated directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Stone spaces and uniformities**: `CompactSpace`, `T2Space`, `TotallyDisconnectedSpace`, `ZeroDimensionalSpace`, and `UniformSpace` (`Mathlib.Topology.UniformSpace.OfCompactT2`, `Mathlib.Topology.Separation.Connected`).
- **Vietoris hyperspaces and Hausdorff uniformity**: `TopologicalSpace.NonemptyCompacts` (`Mathlib.Topology.UniformSpace.Closeds`, `PaperLib.Topology.Hyperspace.Vietoris`, `PaperLib.Topology.Hyperspace.CompactUniformity`).
- **Regular Borel probability measures and weak-* uniformity**: `MeasureTheory.RegularProbabilityMeasure` (`PaperLib.MeasureTheory.Group.CompactConvolution.Basic`, `PaperLib.MeasureTheory.Measure.RadonProbability`, `TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact`, `TauCeti.Analysis.LocallyConvex.WeakDual.Basic`).
- **Minimal, distal, equicontinuous, and Ellis-semigroup actions**: `MulAction.IsMinimal`, `MulAction.IsMinimalSet`, `MulAction.IsAlmostPeriodicPt`, `MulAction.IsDistal`, `MulAction.IsUniformEquicontinuous`, `MulAction.AreDisjoint`, `MulAction.EllisSemigroup`, `MulAction.IsAutoRegular`, and `MulAction.MaximalEquicontinuousFactor` (`PaperLib.Dynamics.Minimal.Factor`, `AlmostPeriodic`, `Distal`, `Disjoint`, `OpenFactor`, `EllisSemigroup.Basic`, `EllisSemigroup.AuslanderEllis`, `Equicontinuous.Coalescence`, `Equicontinuous.FactorQuotient`).
- **Sturmian subshifts and groups**: `Dynamics.sturmianSubshift`, `sturmianPhaseMap` (`PaperLib.Dynamics.SymbolicDynamics.Sturmian`), `Subgroup`, `QuotientGroup`, `AddCircle`, `FreeGroup`, and `Equiv.Perm`.

## Module Map

- `Papers/arxiv_2602_11034.lean`: top-level umbrella module re-exporting all nine paper submodules.
- `Papers/arxiv_2602_11034/Defs.lean`: entourage balls (`ballEntourage`, `hausdorffEntourageSet`), finite-index subgroups and conjugates (`subfin`, `normalSubfin`, `conjSubgroup`, `conjInter`, `IsFundamentalDomain`), scoped instances on `G ⧸ Γ`, `NonemptyCompacts X`, and `RegularProbabilityMeasure X`, actions/morphisms (`IsFactorMap`, `IsFactorOf`, `AreConjugated`, `IsGroupRotation`, `IsSubodometer`, `IsOdometer`), eigensets and scales (`eigenvalues`, `basepointEigenvalues`, `IsScale`, `eigenhull`), and recurrence/quasifactor predicates (`IsGTile`, `IsRegularlyRecurrent`, `IsPointwiseRegularlyRecurrent`, `IsUniformlyRegularlyRecurrent`, `IsIntrinsicallyRegularlyRecurrent`, `IsSettled`, `IsQuasifactor`, `IsMQuasifactor`, `DecomposesIntoSubodometers`, `DecomposesIntoFactors`).
- `Papers/arxiv_2602_11034/Limits.lean`: Section 2.4 inverse-system projections (`scaleProj`), inverse-limit subodometers (`SubodometerLimit`), `UniversalOdometer`, and `EnvelopingOdometer` on `MulAction.EllisSemigroup G X`.
- `Papers/arxiv_2602_11034/AlmostPeriodicity.lean`: Section 3.1 almost periodicity, minimal-component decomposition (`isPointwiseAlmostPeriodic_iff_sUnion_isMinimalSet`), distal actions (`isPointwiseAlmostPeriodic_of_isDistal`), equivalence between equicontinuity and uniform almost periodicity (`isUniformEquicontinuous_iff_isUniformlyAlmostPeriodic`), and normal-subgroup descent (`lem_normalSubgroupMinimalComponents_minimal_counterexample`, `lem_normalSubgroupMinimalComponents`).
- `Papers/arxiv_2602_11034/Subodometers.lean`: Section 2 fundamental-domain composition counterexample and repair (`rem_fundamentalDomainsComposition_counterexample`, `isFundamentalDomain_mul`, `index_mul_relIndex_eq`), induced equicontinuity, finite subodometers, eigenvalue/scale classification (`isFactorOf_iff_eigenvalues_subset`, `isOdometer_tfae`), and universal/enveloping odometer universal properties.
- `Papers/arxiv_2602_11034/RegularRecurrence.lean`: Sections 3.2–3.5 $G$-tile bases (`isRegularlyRecurrent_iff_exists_isGTile_subset`, `isSubodometer_iff_basis_isGTile`), pointwise and uniform regular recurrence (`isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers`, `isSubodometer_iff_isUniformlyRegularlyRecurrent`), induced decompositions of `NonemptyCompacts X` and `RegularProbabilityMeasure X` (`tfae_uniformRegularRecurrence_induced`, `IsSubodometer.decomposesIntoSubodometers_induced`), and intrinsic regular recurrence (`isOdometer_iff_isIntrinsicallyRegularlyRecurrent`).
- `Papers/arxiv_2602_11034/Hyperspaces.lean`: Section 4 (`exists_quasifactor_areConjugated_of_isFactorOf`, `quasifactor_iff_isFactorOf_of_isOdometer`, `isFactorOf_envelopingOdometer_of_isQuasifactor`), settled subgroups (`lem_quasiFactorConstruction_stabilizer`, `lem_quasiFactorConstruction_not_factor`, `isOdometer_iff_forall_isSettled_normal`), infinite odometer characterization (`tfae_isOdometer_hyperspace_quasifactors`), and small phase spaces (`pro_verySmallPhaseSpaces` for $|X| \le 3$).
- `Papers/arxiv_2602_11034/Disjointness.lean`: Section 6 disjointness and common-factor criteria (`HasNoNontrivialCommonFactor`, `areDisjoint_quotient_iff`, `tfae_disjointness_subodometer`, `tfae_noNontrivialCommonFactor_subodometer`, scale criteria, `areDisjoint_iff_hasNoNontrivialCommonFactor_of_isOdometer`, `tfae_disjointness_to_all_subodometers`, and `s3_subodometer_no_nontrivial_odometer_factor`).
- `Papers/arxiv_2602_11034/MeasureQuasifactors.lean`: Section 5 measure conditioning and control (`lem_measureConstructionAndControl`, `lem_factorMapControl`), factors as $\mathcal{M}$-quasifactors (`exists_mQuasifactor_areConjugated_of_isFactorOf`), odometer $\mathcal{M}$-quasifactors (`mQuasifactor_iff_isFactorOf_of_isOdometer`, `isFactorOf_envelopingOdometer_of_isMQuasifactor`), finite $\mathcal{H}$-/$\mathcal{M}$-quasifactor translation (`exists_mQuasifactor_areConjugated_of_finite_isQuasifactor`), and infinite odometer characterization (`tfae_isOdometer_measure_quasifactors`).
- `Papers/arxiv_2602_11034/Examples.lean`: all worked examples and remarks in Sections 3.3, 3.4, 4.4, 6.1, and 6.5 (rational and irrational circle rotations, concentric circles separating pointwise from uniform regular recurrence, cardinality-$3$ non-odometer subodometers over $H \times S_3$ and $F_2$, `D_4` and infinite-group common-factor examples, connected maximal equicontinuous factors, and Sturmian subshifts on Cantor sets).

## Formalization Notes

Source: María Isabel Cortez, Till Hauser, *Induced dynamics and quasifactors for minimal
equicontinuous actions on Stone spaces*, `arXiv:2602.11034v1`,
`main.tex`.

Two minor statement discrepancies in Sections 2.2 and 3.1 require small adjustments, and one
proof-text notation typo appears in Section 5.1. All three are self-contained and leave every
downstream theorem in the paper valid under standard Lean axioms.

### 1. Remark `rem:fundamentalDomainsComposition` (`main.tex:345–350`): factor order in composed fundamental domains

- **Source statement**: Defines a fundamental domain $F \subseteq G$ for $\Lambda \le G$ via unique
  factorization $g = h \lambda$ with $(h, \lambda) \in F \times \Lambda$ (`main.tex:342`), and then
  writes that if $F$ is a fundamental domain of $\Lambda \le G$ and $F'$ is a fundamental domain of
  $\Gamma \le \Lambda$, then $F' F$ is a fundamental domain of $\Gamma \le G$.
- **Discrepancy for non-normal subgroups**: Left fundamental domains compose as $F F'$ rather than
  $F' F$: writing $g = f \lambda$ with $f \in F, \lambda \in \Lambda$ and $\lambda = f' \gamma$ with
  $f' \in F', \gamma \in \Gamma$ gives $g = (f f') \gamma \in (F F') \Gamma$, whereas $F' F$ need
  not be a left transversal when $\Lambda$ is not normal. Explicitly, in $S_3 = \mathrm{Perm}(\{0,1,2\})$
  with $\Lambda = \langle (0\,1) \rangle$, $\Gamma = \{1\}$,
  $F = \{1, (0\,1)(1\,2), (1\,2)\}$, and $F' = \{1, (0\,1)\} \subseteq \Lambda$, $F$ is a
  fundamental domain for $\Lambda \le S_3$ and $F'$ is a fundamental domain for $\Gamma \le \Lambda$,
  but $(1\,2)(0\,1) \notin F' F = \{1, (0\,1), (1\,2), (0\,1)(1\,2)\}$.
- **Counterexample in Lean**: `Papers.arxiv_2602_11034.rem_fundamentalDomainsComposition_counterexample`
  in `Papers/arxiv_2602_11034/Subodometers.lean`.
- **Formalized repair**: The composed fundamental domain is $F \cdot F'$
  (`F * (Subtype.val '' F')`), proved in `Papers.arxiv_2602_11034.isFundamentalDomain_mul`, which
  yields the stated index multiplicativity $[G : \Lambda][\Lambda : \Gamma] = [G : \Gamma]$
  (`Papers.arxiv_2602_11034.index_mul_relIndex_eq`) and index equality criterion
  (`Papers.arxiv_2602_11034.eq_of_le_of_index_eq`).

### 2. Lemma `lem:normalSubgroupMinimalComponents` (`main.tex:593–598`): missing finite-index hypothesis `[Γ.FiniteIndex]`

- **Source statement**: Citing Auslander (1988, Lemma 1.12), states that for any action $(X, G)$,
  any normal subgroup $\Gamma \le G$, and any almost periodic point $x \in X$ for $(X, G)$, the point
  $g \cdot x$ is almost periodic for $(X, \Gamma)$ for every $g \in G$. (In Auslander 1988,
  Lemma 1.12 assumes a syndetic normal subgroup, which for subgroups is equivalent to finite index.)
- **Discrepancy without finite index**: Without assuming `[Γ.FiniteIndex]` (equivalently, that
  $\Gamma$ is syndetic in $G$), the conclusion can fail even for minimal continuous actions on
  compact Stone spaces. Taking $G = \mathbb{Z}^2$ acting by translation on $\{0, 1\}^{\mathbb{Z}^2}$,
  the infinite-index normal subgroup $\Gamma = \mathbb{Z} \times \{0\} \trianglelefteq G$, and the
  compact minimal subshift $S = \overline{G \cdot p} \subseteq \{0, 1\}^{\mathbb{Z}^2}$ generated by
  $$p(m, n) = \begin{cases} 1 & \text{if } n = 0 \text{ and } m = 0, \\ 0 & \text{if } n = 0 \text{ and } m \neq 0, \\ \mathbf{1}_{2^{v_2(|n|) + 1} \mid m} & \text{if } n \neq 0, \end{cases}$$
  the basepoint $x = p \in S$ is $G$-almost periodic (since $(S, G)$ is compact and minimal),
  whereas $(1 \cdot x) = x$ is not $\Gamma$-almost periodic because $\Gamma$ returns to the clopen
  cylinder $\{q \in S \mid q(0, 0) = 1\}$ only at $(0, 0)$.
- **Counterexample in Lean**: `Papers.arxiv_2602_11034.lem_normalSubgroupMinimalComponents_minimal_counterexample`
  and `Papers.arxiv_2602_11034.lem_normalSubgroupMinimalComponents_counterexample` in
  `Papers/arxiv_2602_11034/AlmostPeriodicity.lean`.
- **Formalized repair**: Adding `[Γ.FiniteIndex]` restores the descent statement unconditionally for
  every compact Hausdorff continuous action (`Papers.arxiv_2602_11034.lem_normalSubgroupMinimalComponents`
  in `Papers/arxiv_2602_11034/AlmostPeriodicity.lean`). Notice that in the paper's proof of
  Proposition `pro:regularlyRecurrentPointsAndGTiles` (`main.tex:614–620`), the lemma is applied
  exclusively to a finite-index normal subgroup $\Gamma$, so all downstream results are unaffected.

### 3. Lemma `lem:measureConstructionAndControl` (`main.tex:1250, 1252` proof): notation `|\Gamma|` in place of `[G : \Gamma]`

- **Proof-text note**: In the proof of `lem:measureConstructionAndControl`, lines `main.tex:1250`
  and `main.tex:1252` write $\epsilon^\Gamma := (2|\Gamma|)^{-1}$ and
  $\theta(A_1^\Gamma) = 1/|\Gamma| > 0$, where the finite number of coset-partition classes
  $n = [G : \Gamma] = |G/\Gamma|$ (`Γ.index`, finite since $\Gamma \in S \subseteq \mathrm{Sub}_{\mathrm{fin}}(G)$)
  is meant (whereas $|\Gamma|$ may be infinite). The lemma statement itself (`main.tex:1233–1239`)
  is unaffected and holds as stated (`Papers.arxiv_2602_11034.lem_measureConstructionAndControl` in
  `Papers/arxiv_2602_11034/MeasureQuasifactors.lean`).
