# Multi-Factorial Gap-Filling in Genome-Scale Metabolic Models (GEMs)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Philip Kilby, Sevvandi Kandanaarachchi, Matthew J. Morgan, Amy M. Paten,
Mariana Velasque, Andrew C. Warden, and Juan P. Molina Ortiz, *A Combinatorial Optimisation
Approach to Multi-factorial Gap-filling in Genome-scale Metabolic Models (GEMs)*
(`arXiv:2604.25233v1`, dated `2026-04-28`).

## Formalization Notes

All references below are to the compiled text of `main.tex`
(`arXiv:2604.25233v1`, dated `2026-04-28`).

### 1. Omitted flux nonnegativity in `pFBA`, `GF`, `pFBA(c)`, `pFBA(k, ŷ, c)`, and the negative-flux discrepancy in $C_u(x)$

- **Compiled source locations**: Section 2 ("GEMs and FBA", Eqs. (1)–(3), L176–183); Section 3.1
  ("MILP formulation of single media gap-filling problem", Eqs. (4)–(7), L216–231); Section 3.2
  ("Cost-weighted pFBA", Eq. (8), L243–245); Section 4.1 ("Multi-factorial gap-filling
  formulation", Eqs. (9)–(11), L258–264); Section 5.1 ("Objectives — Cost $C(x)$", L280–283).
- **Note**:
  Section 2 notes that reversible reactions are modeled either directly or by splitting into
  unidirectional forward/reverse variables, and then states Eqs. (1)–(11) with only the upper flux
  constraints $x_i \le U_i$ (or $x_i \le y_i U_i$) and no explicit nonnegativity bounds
  $x_r \ge 0$. Under literal feasibility without $x_r \ge 0$:
  1. A reversible two-reaction futile cycle satisfying all positivity assumptions ($S_j, D_j, U_i,
     c_i, \alpha > 0$) and biomass metabolite consumption admits $x_0 = x_1 = -t$ for arbitrarily
     large $t > 0$, rendering the literal `pFBA` and `pFBA(c)` minimization objectives unbounded
     below.
  2. In the literal gap-filling MILP `GF` (Eqs. (4)–(7)), fixing $y \equiv 0$ still admits
     arbitrarily negative cycle fluxes and strictly positive spurious biomass flux ($x_{\mathrm{biomass}}
     > 0$) with objective tending to $-\infty$, contradicting the Section 3.1 statement (L228–230)
     that Eq. (6) prevents flux unless $y_i = 1$.
  3. Section 5.1 prose (L280–281) defines used reactions as those carrying "nonzero flux in at
     least one medium", whereas the displayed sum on L282 writes
     $C_u(x) = \sum_{i \in R} RC_i \, \mathbb{I}(\max_k x_i^k > 0)$. If negative fluxes were
     permitted, a reaction with $x_i^k = -1$ carries nonzero flux while $\max_k x_i^k \le 0$.
- **Compiling Lean counterexamples and amended statements**:
  - [`Pfba.lean`](Papers/arxiv_2604_25233/Pfba.lean): `Papers.arxiv_2604_25233.MetabolicGapFill.futileCycleNet_literal_unboundedBelow` and
    `Papers.arxiv_2604_25233.MetabolicGapFill.exists_pfbaLiteral_unboundedBelow` show unboundedness below of literal
    `IsPfbaLiteralFeasible` problems; adding explicit `0 ≤ x r` in `Papers.arxiv_2604_25233.MetabolicGapFill.IsPfbaFeasible`
    yields boundedness and strong LP duality (`Papers.arxiv_2604_25233.MetabolicGapFill.futileCycleNet_optimal_exists`,
    `Papers.arxiv_2604_25233.MetabolicGapFill.exists_isCostPfbaOptimal_of_stoich_neg`).
  - [`GapFillFormulations.lean`](Papers/arxiv_2604_25233/GapFillFormulations.lean):
    `Papers.arxiv_2604_25233.MetabolicGapFill.futileCycleNet_gfLiteral_nonzero_flux_of_y_eq_zero`,
    `Papers.arxiv_2604_25233.MetabolicGapFill.exists_gfLiteral_nonzero_flux_of_y_eq_zero`, and
    `Papers.arxiv_2604_25233.MetabolicGapFill.exists_gfLiteral_pos_biomass_of_y_eq_zero` witness nonzero flux and positive
    biomass under `IsGfLiteralFeasible` at `y = 0`; zero flux when disabled is established for
    `Papers.arxiv_2604_25233.MetabolicGapFill.IsGfFeasible` in `Papers.arxiv_2604_25233.MetabolicGapFill.IsGfFeasible.flux_eq_zero_of_eq_zero`,
    and Eqs. (9)–(11) inherit explicit nonnegativity through `Papers.arxiv_2604_25233.MetabolicGapFill.IsMultiMediumFeasible`
    and `Papers.arxiv_2604_25233.MetabolicGapFill.IsMultiMediumOptimal`.
  - [`ObjectivesAndPareto.lean`](Papers/arxiv_2604_25233/ObjectivesAndPareto.lean):
    `Papers.arxiv_2604_25233.MetabolicGapFill.exists_usedReactions_neg_flux_mismatch` exhibits the mismatch between
    `0 < max_k x_i^k` and `∃ k, x_i^k ≠ 0` on `IsPfbaLiteralFeasible`, while
    `Papers.arxiv_2604_25233.MetabolicGapFill.usedReactions_iff_exists_ne_zero` proves equivalence under nonnegativity.

### 2. Unconditional minimum and unguarded division in Algorithm 2

- **Compiled source locations**: Appendix A.1 ("Calculation of taxonomy-based reaction costs",
  L678–679, L726–748) versus Algorithm 2 ("The taxonomic weight calculation algorithm", L779 and L789).
- **Note**:
  Line 779 writes $p^k_i = n^k_i / m^k$ without guarding $m^k = 0$ (no database GEM matching at
  rank $k$). Furthermore, even when $m^k > 0$ holds at all six ranks, line 789 sets
  $w_i = \min_k w^k_i$ across all ranks $k \in \{\mathrm{species}, \dots, \mathrm{phylum}\}$.
  Because the rank cost intervals satisfy $u_{\mathrm{species}} = 2 \le l_k \le w^k_i$ for every
  broader rank $k \ge \mathrm{genus}$, any reaction absent at species rank ($n^{\mathrm{species}}_i
  = 0$, $p^{\mathrm{species}}_i = 0$) receives $w^{\mathrm{species}}_i = 2$, collapsing
  $\min_k w^k_i$ to $2$ regardless of whether the reaction first appears at genus, family, order,
  class, or phylum rank—contrary to the prose specification on L735–738 ("if the target matches
  first in genus then the genus cost range is used, etc.").
- **Compiling Lean counterexample and amended statement**:
  - [`Taxonomy.lean`](Papers/arxiv_2604_25233/Taxonomy.lean): `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCostLiteral` formalizes the
    literal Algorithm 2 expression, and `Papers.arxiv_2604_25233.MetabolicGapFill.exists_taxonomicLiteral_rankCollapse`
    builds a 4-organism reference database (`Papers.arxiv_2604_25233.MetabolicGapFill.rankCollapseGem`) satisfying
    $0 < m^k$ at every taxonomic rank on which both a genus-supported reaction (`1`) and a
    phylum-only reaction (`0`) evaluate under `taxonomicCostLiteral` to `2`.
  - The amended formulation `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost` guards $m^k = 0$ in `reactionProp`
    and minimizes only over `observedRanks` (`0 < reactionMatchCount`), falling back to the maximum
    plausibility penalty `rankUpperBound .phylum = 6250` when unobserved at all ranks, and evaluating
    reaction `1` to $6 \in [2, 10)$ and reaction `0` to $3750 \in [1250, 6250)$
    (`Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_eq_firstObserved`,
    `Papers.arxiv_2604_25233.MetabolicGapFill.taxonomicCost_lt_of_finer_match`).

### 3. Single-component Pareto archive update criterion in Section 6.2

- **Source location**: Section 6.2 ("Algorithm components — Best, incumbent, and Pareto updates", L419).
- **Note**:
  Line 419 writes: *"the Pareto archive is updated when the current GEM dominates an archive
  member on at least one objective component."* Strictly improving one member of a valid Pareto
  archive in a single objective coordinate does not imply Pareto non-dominance relative to the rest
  of the archive; inserting such a candidate can violate the mutual non-dominance property of the
  archive (or fail to dominate any member).
- **Compiling Lean counterexample and amended statement**:
  - [`ObjectivesAndPareto.lean`](Papers/arxiv_2604_25233/ObjectivesAndPareto.lean):
    `Papers.arxiv_2604_25233.MetabolicGapFill.exists_singleComponentImprovement_paretoDominated` constructs a
    two-metabolite, three-reaction metabolic network across two active media with three distinct
    multi-medium cost-weighted pFBA-optimal GEMs (`IsCostPfbaOptimal` on `gatedNetwork`): `{a, b}`
    forms a valid `IsParetoArchive` under `multiFacObjectiveVec`, candidate `u` strictly improves
    archive member `a` in normalized taxonomic cost ($3 < 5$), yet `b` strictly Pareto-dominates `u`
    (`J b < J u`), so neither `{a, b, u}` nor `{b, u}` is an `IsParetoArchive`.
  - Filtering dominated members via full Pareto non-dominance
    (`Papers.arxiv_2604_25233.MetabolicGapFill.paretoArchiveInsert`)
    preserves `IsParetoArchive` (`Papers.arxiv_2604_25233.MetabolicGapFill.isParetoArchive_paretoArchiveInsert`).

## Source & Attribution

- **Title**: *A Combinatorial Optimisation Approach to Multi-factorial Gap-filling in Genome-scale Metabolic Models (GEMs)*
- **Author(s)**: Philip Kilby, Sevvandi Kandanaarachchi, Matthew J. Morgan, Amy M. Paten, Mariana Velasque, Andrew C. Warden, Juan P. Molina Ortiz
- **Copyright**: Copyright © 2026 Philip Kilby, Sevvandi Kandanaarachchi, Matthew J. Morgan, Amy M. Paten, Mariana Velasque, Andrew C. Warden, Juan P. Molina Ortiz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25233v1 (`arXiv:2604.25233v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical models, optimization formulations, structural theorems,
algorithmic invariants, and concrete small-network examples across Sections 1–7.3, the Section 7.5
objective-weight regimes, Appendix A.1, and Appendices C.1–C.2 of
`main.tex`, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`s or
extra axioms:

- Core metabolic network (`MetabolicNetwork`), medium condition (`MediumCondition`), `{0, 1}`
  reaction availability vectors (`boolVec`), taxonomic hierarchy (`TaxonomicRank`,
  `OrganismTaxonomy`), ALNS operators (`SearchOperator`), and `MultiFacConfig` parameter presets.
- Single-medium `pFBA`, cost-weighted `pFBA(c)`, inequality-form linear programming strong
  duality, boundedness from biomass consumption, flux-cap and parameter monotonicity, and
  Appendix C.1–C.2 network analysis (`abdh_mass_balanced`, `sampleMetNet`).
- Appendix A.1 taxonomic reaction plausibility weighting (`taxonomicCost`), rank-separation
  inequalities, and *Vulpes vulpes* / *Canis lupus* database witnesses.
- Multi-factorial outer objective (`normCost`, `growthMatchError`, `kendallLoss`, calibrated
  `rmsBiomassError`, `mapeBiomassError`), weighted scalarization Pareto efficiency (`outerObj`)
  under Table 1 and Section 7.5 regimes, and Pareto archive invariance (`IsParetoArchive`,
  `paretoArchiveInsert`).
- Single-medium gap-filling MILP (`GF`, mixed-binary LP relaxation lower bound), multi-medium
  `pFBA(k, ŷ, c)`, and `activeMedia` preprocessing soundness.
- `MIP-Seq` and `LP-Seq` sequential baseline trajectories, reaction-set monotonicity, `1.01`
  cost lock-in invariants, order dependence, and false-positive growth witnesses.
- `MultiFac` ALNS and tabu components: reaction eligibility, `overMinusUnderWeight`, runaway cycle
  detection and `IsRunawayChoice`, roulette-wheel sampling, `applyReactionMove` monotonicity,
  `IsInitialScanTrace`, `enforcedOperator?`, incumbent/best acceptance, `moveTabuTenure`,
  `updateTabuList`, `adaptiveReward`, and unconditional probability normalization for
  Ropke–Pisinger updates (`sum_updatedOpProbs_eq_one`).

**Out of scope:** Empirical computational experiments on AGORA2 GEM databases, Biolog EcoPlate and
optical density growth datasets, HiGHS server timings, and graphical figures reported in
Sections 7.4–7.6 (apart from the Section 7.5 weight regimes), Appendix B (Figure 2), and
Appendix D (Tables 2–4, 6–8, and Figure 1 of `main.tex`).

## Modules and Section Correspondence

All paper declarations below live inside namespace `Papers.arxiv_2604_25233.MetabolicGapFill`.

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2, 6.1, 7; App. A.1, C.1–C.2 | [`Defs.lean`](Papers/arxiv_2604_25233/Defs.lean) | `MetabolicNetwork`, `MediumCondition`, `TaxonomicRank`, `SearchOperator`, `MultiFacConfig`, `abdh_mass_balanced`, `sampleMetNet` |
| Sec. 2, 3.2, 6.2; App. C.2 | [`Pfba.lean`](Papers/arxiv_2604_25233/Pfba.lean) | `IsPfbaFeasible`, `IsCostPfbaOptimal`, `pfbaMaxBiomass`, `exists_isCostPfbaOptimal_of_stoich_neg`, `costPfbaOptVal_antitone_upperBound`, `exists_pfbaLiteral_unboundedBelow` |
| App. A.1, Algorithm 2 | [`Taxonomy.lean`](Papers/arxiv_2604_25233/Taxonomy.lean) | `ReferenceGem`, `reactionProp`, `rankReactionWeight`, `taxonomicCost`, `taxonomicCost_lt_of_finer_match`, `exists_taxonomicLiteral_rankCollapse` |
| Sec. 4–5.2, 6.2, 7.5 | [`ObjectivesAndPareto.lean`](Papers/arxiv_2604_25233/ObjectivesAndPareto.lean) | `normCost`, `growthMatchError`, `kendallLoss`, `rmsBiomassError`, `mapeBiomassError`, `outerObj_min_isEfficient`, `paretoArchiveInsert`, `exists_singleComponentImprovement_paretoDominated` |
| Sec. 3.1, 4.1, 6.2 | [`GapFillFormulations.lean`](Papers/arxiv_2604_25233/GapFillFormulations.lean) | `gatedNetwork`, `IsGfFeasible`, `IsGfOptimal`, `gfProgram`, `IsMultiMediumOptimal`, `activeMedia`, `exists_gfLiteral_pos_biomass_of_y_eq_zero` |
| Sec. 1, 7.1–7.3 | [`SequentialBaselines.lean`](Papers/arxiv_2604_25233/SequentialBaselines.lean) | `IsMipSeqTrajectory`, `IsLpSeqTrajectory`, `exists_isMipSeqTrajectory_of_stoich_neg`, `exists_mipSeq_order_dependence`, `exists_lpSeq_order_dependence`, `exists_seq_falsePositive_growth` |
| Sec. 6–6.2, Table 1 | [`Algorithm.lean`](Papers/arxiv_2604_25233/Algorithm.lean) | `IsRunawayChoice`, `opReactionWeight`, `rouletteProb`, `IsInitialScanTrace`, `enforcedOperator?`, `moveTabuTenure`, `updatedOpProbs`, `sum_updatedOpProbs_eq_one`, `exists_runawayCycle_eliminated` |
| Umbrella export | [`../arxiv_2604_25233.lean`](Papers/arxiv_2604_25233/) | Exports all seven modules above |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2604_25233
```
