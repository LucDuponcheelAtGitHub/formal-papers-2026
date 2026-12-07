# Combinatorial Covering Properties in an Uncountable Setting: Canonical Examples

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.16937v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies observed when formalizing compiled sections of
`HBS_v1.tex` (`arXiv:2606.16937v1`).

### 1. Tower order-type indexing in Theorem 6.3 and Theorem 7.1

- **Compiled source locations**: `HBS_v1.tex` (`arXiv:2606.16937v1`),
  Section 6 definition of $\kappa$-tower (lines 1014–1018), Theorem 6.3
  (statement lines 1031–1033, proof lines 1278–1319), and Theorem 7.1
  (statement lines 1327–1330, proof lines 1331–1390).
- **Note**: Section 6 defines a $\kappa$-tower as a subset
  $X = \{x_\alpha : \alpha < \lambda\} \subseteq [\kappa]^\kappa$ indexed by an arbitrary ordinal
  $\lambda$ such that $x_\beta \subseteq_\kappa^* x_\alpha$ for $\alpha < \beta < \lambda$, $X$ is
  $\kappa$-centered, and $X$ has no $\kappa$-pseudointersection. Theorem 6.3 and
  Theorem 7.1 are then stated for an unbounded $\kappa$-tower $X$ *of size*
  $\mathfrak{p}_\kappa$ (respectively, *of size* $\mathfrak{b}_\kappa$), while both proofs
  immediately enumerate $X = \{x_\alpha : \alpha < \mathfrak{b}_\kappa\}$ along the initial ordinal
  $\mathrm{ord}(\mathfrak{p}_\kappa) = \mathrm{ord}(\mathfrak{b}_\kappa)$ so that every proper
  initial segment $X_\gamma = \{x_\alpha : \alpha < \gamma\} \cup \mathsf{Q}_\kappa$ has
  cardinality strictly below $\mathfrak{p}_\kappa$ (respectively, $\mathfrak{b}_\kappa$).

  If "of size $\mathfrak{p}_\kappa$" (respectively, "of size $\mathfrak{b}_\kappa$") is read
  literally as cardinality $|X| = \mathfrak{p}_\kappa$ (respectively, $|X| = \mathfrak{b}_\kappa$)
  allowing non-initial ordinal indexing $\lambda$, then both literal statements fail whenever any
  unbounded $\kappa$-tower of cardinality $\mathfrak{b}_\kappa$ exists (in particular whenever
  $\mathfrak{p}_\kappa = \mathfrak{b}_\kappa$, $\mathfrak{t}_\kappa = \mathfrak{b}_\kappa$, or
  $\mathfrak{b}_\kappa < \mathfrak{d}_\kappa$). Specifically, splitting $\kappa$ into disjoint
  $\kappa$-sized pieces $A$ (non-successor ordinals, containing $0$) and $B$ (successor ordinals),
  taking $A' := \{l < \kappa : l \text{ is a limit ordinal}\} \subseteq A \setminus \{0\}$,
  pushing an unbounded $\kappa$-tower sequence of order type $\mathrm{ord}(\mathfrak{b}_\kappa)$
  onto $B$ (giving $\{z_\alpha\}$) and onto $A'$ (giving $\{a_\beta\}$), and concatenating along
  the ordinal $\lambda = \mathrm{ord}(\mathfrak{b}_\kappa) + \mathrm{ord}(\mathfrak{b}_\kappa)$
  via
  \[
    w(\alpha):= A \cup z_\alpha \quad (\alpha < \mathfrak{b}_\kappa),
    \qquad
    w(\mathfrak{b}_\kappa + \beta):= a_\beta \quad (\beta < \mathfrak{b}_\kappa)
  \]
  produces an unbounded $\kappa$-tower $W = \mathrm{range}(w) \subseteq [\kappa]^\kappa$ of
  cardinality $|W| = \mathfrak{b}_\kappa$ (and $|W| = \mathfrak{p}_\kappa$ when
  $\mathfrak{p}_\kappa = \mathfrak{b}_\kappa$). However, the closed subset
  $F := \{y \in \mathcal{P}(\kappa) : A \subseteq y\}$ satisfies
  $(W \cup \mathsf{Q}_\kappa) \cap F = \{A \cup z_\alpha : \alpha < \mathfrak{b}_\kappa\}$, whose
  continuous image under $y \mapsto y \cap B$ is $\{z_\alpha : \alpha < \mathfrak{b}_\kappa\}$,
  which is both $\le_\kappa^*$-unbounded and $\kappa$-centered without a $\kappa$-pseudointersection.
  Hence $(W \cup \mathsf{Q}_\kappa) \cap F$, and therefore $W \cup \mathsf{Q}_\kappa$ itself, is
  neither $\kappa$-Hurewicz, nor $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$, nor a
  $\gamma_\kappa$-space.
- **Compiling counterexamples**:
  - `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_not_isKappaHurewicz` in
    `Papers/arxiv_2606_16937/GammaSelection.lean` (Theorem 7.1 counterexample under the existence of
    any unbounded $\kappa$-tower of cardinality $\mathfrak{b}_\kappa$).
  - `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_card_eq_p_not_isGammaKappaSpace` in
    `Papers/arxiv_2606_16937/GammaSelection.lean` (Theorem 6.3 counterexample under
    $\mathfrak{p}_\kappa = \mathfrak{b}_\kappa$).
- **Adjusted formulation formalized**:
  - `Papers.arxiv_2606_16937.isGammaKappaSpace_tower_union_smallSubsetsSpace` in
    `Papers/arxiv_2606_16937/GammaSpace.lean` states Theorem 6.3 for unbounded
    $\kappa$-tower sequences indexed by the initial ordinal
    `(Cardinal.kappaPseudoIntersectionNumber κ).ord` (with unconditional existence under
    $\mathfrak{p}_\kappa = \mathfrak{b}_\kappa$ in `exists_gammaKappaSpace_tower_of_p_eq_b`).
  - `Papers.arxiv_2606_16937.hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace` in
    `Papers/arxiv_2606_16937/GammaSelection.lean` states Theorem 7.1 for unbounded
    $\kappa$-tower sequences indexed by `(Cardinal.kappaBoundingNumber κ).ord` (with existence
    corollaries under $\mathfrak{t}_\kappa = \mathfrak{b}_\kappa$ in
    `exists_gammaSingleSelection_tower_of_t_eq_b` and under
    $\mathfrak{b}_\kappa < \mathfrak{d}_\kappa$ in
    `exists_gammaSingleSelection_tower_of_b_lt_d`).

## Source & Attribution

- **Title**: *Combinatorial covering properties in an uncountable setting: canonical examples*
- **Author(s)**: Ayelet Amsalem, Adi Jarden, Michał Pawlikowski, Piotr Szewczak, Boaz Tsaban, Lyubomyr Zdomskyy
- **Copyright**: Copyright © 2026 Ayelet Amsalem, Adi Jarden, Michał Pawlikowski, Piotr Szewczak, Boaz Tsaban, Lyubomyr Zdomskyy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16937 (`arXiv:2606.16937v1`); arXiv math.GN, math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in `Papers/arxiv_2606_16937/` and its supporting generalized Baire
  library in `PaperLib/SetTheory/Descriptive/GeneralizedBaire/` is proved unconditionally under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom
  pillars or extra set-theoretic axioms assumed globally (large-cardinal and cardinal-invariant
  assumptions such as `Cardinal.IsInaccessible κ`, `Cardinal.IsWeaklyCompactCardinal κ`,
  `Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ`, and
  `Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ` appear as explicit theorem
  hypotheses matching the preprint).
- **Compiled source coverage**: Covers all compiled definitions, facts, remarks, propositions,
  lemmas, corollaries, and theorems of Sections 1–7 of `HBS_v1.tex`
  (`arXiv:2606.16937v1`). The uncompiled `\iffalse...\fi` draft material (lines 1423–2026) and the
  open problems of Section 8 are not formalized as theorems.
- **Statement clarifications**: Two theorems in Sections 6 and 7 (Theorem 6.3 and Theorem 7.1) are
  proved for unbounded $\kappa$-towers indexed by the initial ordinals
  $\mathrm{ord}(\mathfrak{p}_\kappa)$ and $\mathrm{ord}(\mathfrak{b}_\kappa)$ respectively,
  matching the paper's proofs; compiling counterexamples for non-initial ordinal indexing are
  documented in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2606_16937/`, namespace `Papers.arxiv_2606_16937`)

- [`GalvinMiller.lean`](Papers/arxiv_2606_16937/GalvinMiller.lean): Section 2 — normal interval partitions,
  `smallSubsetsSpace` ($\mathsf{Q}_\kappa$), ambient containment for $\kappa$-covers, and the
  generalized Galvin–Miller lemma (`galvinMiller_of_omegaKappaCover`,
  `galvinMiller_of_gammaKappaCover`).
- [`HurewiczScale.lean`](Papers/arxiv_2606_16937/HurewiczScale.lean): Section 3 — $\mathfrak{b}_\kappa$-scale sets
  `scaleSet`, combinatorial $\kappa$-Hurewicz characterization and $\mathfrak{b}_\kappa$
  uniformities, Theorem `isKappaHurewicz_scaleSet` ($\mathfrak{b}_\kappa$-scale sets are
  $\kappa$-Hurewicz), boundedness of $\kappa$-compact continuous images in $\kappa$, and
  $\mathfrak{b}_\kappa$-concentration under weak compactness.
- [`BlockPartition.lean`](Papers/arxiv_2606_16937/BlockPartition.lean): Section 4 — directed-supremum club closure,
  big-interval partitions (`exists_strictMono_card_inter_Ico_ge_five`,
  `exists_strictMono_card_inter_Ioo_ge_four`), iterated jumps `iterJump`, block quotients
  `blockQuot`, and successor correspondence between $a$ and $\overline{a}$.
- [`JumpingSets.lean`](Papers/arxiv_2606_16937/JumpingSets.lean): Section 4 — block unions `blockUnion`, jumping over
  $< \mathfrak{d}_\kappa$-sized families (`exists_largeSubset_leFreqLarge_blockUnion`),
  simultaneous complement jumping (`exists_largeSubset_blockUnion_and_compl_leFreqLarge`), and
  splitting witnesses (`exists_splitSubset_leFreqLarge`, `exists_splitSubset_not_leModSmall`).
- [`HurewiczProblem.lean`](Papers/arxiv_2606_16937/HurewiczProblem.lean): Sections 4–5 — $\kappa$-Menger characterization
  and $\mathrm{non}(\kappa\text{-Menger}) = \mathfrak{d}_\kappa$, $\lambda$-unbounded
  concentration and $\kappa$-Menger corollaries, solution of the $\kappa$-Hurewicz Problem
  (`exists_isKappaMenger_and_not_isKappaHurewicz`), refutation of the $\kappa$-Menger Conjecture
  (`not_kappaMengerConjecture`), and the Bartoszyński–Tsaban $\mathfrak{d}_\kappa$-concentrated
  construction.
- [`GammaSpace.lean`](Papers/arxiv_2606_16937/GammaSpace.lean): Section 6 — cardinal invariant chain
  $\kappa^+ \le \mathfrak{p}_\kappa \le \mathfrak{t}_\kappa \le \mathfrak{b}_\kappa \le
  \mathfrak{d}_\kappa \le 2^\kappa$, Korch–Weiss and continuous-centered characterizations, club
  intersections, Remark 6.7 limit-interval counterexample (`limitIntervalUnion`), bounding club
  towers, unbounded-restriction obstruction, unbounded tower existence characterizations, interval
  boundedness characterization, the $\gamma_\kappa$-tower lemma, and the $\gamma_\kappa$-space
  theorem (`isGammaKappaSpace_tower_union_smallSubsetsSpace`).
- [`GammaSelection.lean`](Papers/arxiv_2606_16937/GammaSelection.lean): Section 7 — the
  $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ theorem for unbounded $\kappa$-towers of
  order type $\mathrm{ord}(\mathfrak{b}_\kappa)$
  (`hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace`), existence of unbounded
  $\kappa$-towers under $\mathfrak{b}_\kappa < \mathfrak{d}_\kappa$
  (`exists_unbounded_kappaTowerSeq_of_b_lt_d`), and the non-initial ordinal tower counterexamples
  (`exists_unbounded_kappaTower_not_isKappaHurewicz`,
  `exists_unbounded_kappaTower_card_eq_p_not_isGammaKappaSpace`).

### Supporting Reusable Library (`PaperLib/SetTheory/Descriptive/GeneralizedBaire/`)

- `Combinatorics.lean`: Regular cardinal order helpers on `κ.ord.ToType`, subset/function families
  ($[\kappa]^{<\kappa}$, $[\kappa]^\kappa$, $[\kappa]^{\kappa,\kappa}$, $\kappa^{\uparrow\kappa}$),
  increasing enumerations, dominance $\le_\kappa^*$ / $\le_\kappa^\kappa$, $\kappa$-centeredness,
  and $\kappa$-pseudointersections.
- `Invariants.lean`: Generalized cardinal invariants $\mathfrak{b}_\kappa$, $\mathfrak{d}_\kappa$,
  $\mathfrak{p}_\kappa$, $\mathfrak{t}_\kappa$, $\kappa$-towers, $\mathfrak{b}_\kappa$-scales,
  $\lambda$-unboundedness, and ZFC existence and inequality theorems.
- `Topology.lean`: $\kappa$-product topology, `KappaCantor`, `KappaPowerset`, `KappaBaire`,
  $P_\kappa$-space instances (`TopologicalSpace.IsPKappaSpace`), clopen cylinder bases, and
  canonical homeomorphisms.
- `Selections.lean`: $\kappa$-compactness, $K_\kappa$-spaces, $\kappa$-Lindelöf spaces, weakly
  compact cardinals (`Cardinal.IsWeaklyCompactCardinal`), generalized cover classes
  ($\mathcal{O}_\kappa$, $\Omega_\kappa$, $\Gamma_\kappa$), $\kappa$-selection principles,
  $\kappa$-Hurewicz, $\kappa$-Menger, $\gamma_\kappa$, $\lambda$-concentration, and
  $\mathrm{non}(P)$.
- `Characterizations.lean`: Pairwise-disjoint clopen refinements, continuous strictly increasing
  majorization, combinatorial characterizations of $\kappa$-Hurewicz, $\kappa$-Menger, and
  $\gamma_\kappa$-spaces, the Korch–Weiss selection equivalence, and uniformity cardinal
  identities.
