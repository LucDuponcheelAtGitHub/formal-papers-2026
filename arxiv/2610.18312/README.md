# Critical Oriented Percolation Enhanced Along Random Supercritical Horizontal Lines

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Critical oriented percolation enhanced along random supercritical horizontal lines"* by Lucas Leproult and Maria Eulália Vares (`arXiv:2610.18312`).

## Source & Attribution

- **Title**: *Critical oriented percolation enhanced along random supercritical horizontal lines*
- **Author(s)**: Lucas Leproult, Maria Eulália Vares
- **Copyright**: Copyright © 2026 Lucas Leproult, Maria Eulália Vares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18312 (`arXiv:2610.18312`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and theorems in `main.tex` (`arXiv:2610.18312v2`, 13 October 2026) are formalized with zero `sorry`s in `Papers/arxiv_2610_18312/` under namespace `Papers.arxiv_2610_18312`, together with reusable probability and ergodic-theory infrastructure in `PaperLib/`.

## Axioms

All paper-specific developments, as well as Liggett's subadditive ergodic theorem (`PaperLib.Probability.Ergodic.LiggettSubadditive`) and the conditional and unconditional Liggett–Schonmann–Stacey bounded-degree stochastic domination theorems (`PaperLib.Probability.Percolation.DependentDomination`), are proved purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The final box-crossing and geometric-defect steps rely on two peer-reviewed published external theorems axiomatized via `PaperLib` megatheorems in `PaperLib.Probability.OrientedPercolation.Pillars`:

1. `ProbabilityTheory.duminilCopin_tassion_teixeira_critical_box_crossing` (Duminil-Copin, Tassion & Teixeira, *Probab. Theory Related Fields* 171 (2018), 685–708): critical oriented site percolation box-crossing lower bounds.
2. `ProbabilityTheory.hilario_sa_sanchis_teixeira_geometric_defects` (Hilário, Sá, Sanchis & Teixeira, *Probab. Theory Related Fields* 195 (2026), 451–496, Theorem 8.2): almost-sure quenched survival of oriented bond percolation with i.i.d. geometric time-layer defects (used via `ProbabilityTheory.hilario_sa_sanchis_teixeira_integral_pos`).

## Main Theorems

- `Papers.arxiv_2610_18312.percolationTheta_pos`: for every $p_G > \widetilde{p}_c^{\mathrm{site}}$ and every bad-line density $\delta < 1$, the annealed survival probability satisfies $\Theta(p_G, \widetilde{p}_c^{\mathrm{site}}, \delta) > 0$.
- `Papers.arxiv_2610_18312.ae_quenchedMeasure_crit_infinite_pos`: for every $p_G > \widetilde{p}_c^{\mathrm{site}}$ and every $\delta < 1$, the quenched survival probability $\mathbb{P}^\xi(|C_0| = \infty)$ is strictly positive for `envMeasure δ`-almost every environment $\xi$.
- `Papers.arxiv_2610_18312.main_theorem`: paired statement combining both assertions (Theorem 1.1 and quenched survival positivity), verified non-vacuous on the strictly interior parameter pair $p_G = 2047 / 2048 \in (\widetilde{p}_c^{\mathrm{site}}, 1)$ and $\delta = 1 / 2 \in (0, 1)$ by `Papers.arxiv_2610_18312.nonvacuous_intended_domain_main_theorem`.
- `Papers.arxiv_2610_18312.exists_renorm_percolation_pos`: positive probability of an infinite open path from $(0, 0)$ in the multi-scale renormalized lattice $\mathbb{V}$ for all sufficiently large scales $L$.
- `Papers.arxiv_2610_18312.critEdgeSpeed_pos` and `Papers.arxiv_2610_18312.two_mul_sub_mul_one_sub_le_critEdgeSpeed`: existence and linear lower bound $\alpha(\delta) \ge 2(p_G - \widetilde{p}_c^{\mathrm{site}})(1 - \delta) > 0$ for the right-edge speed.

## Module Map

### Paper Modules (`Papers/arxiv_2610_18312/`)

- `Papers/arxiv_2610_18312/Model.lean`: layered environment `EnvConfig`, `envMeasure`, `quenchedMeasure`, simultaneous coupling `CouplingSpace` / `couplingMeasure`, quenched Kolmogorov zero–one law, horizontal lines `lineCoords`, reachable sets `reachSet`, semigroup identity, and right/left edges `rightEdgeEReal`, `leftEdgeEReal`, `rightEdgeInt`, `leftEdgeInt`.
- `Papers/arxiv_2610_18312/Filtration.lean`: height filtration `heightFiltration`, future $\sigma$-algebra `aboveHeightSigma`, spatial reflection law symmetry, and space-time shift stationarity and independence of edge increments.
- `Papers/arxiv_2610_18312/BasicLemmas.lean`: nonemptiness of reachable sets, exponential left-tail bounds, $L^1$ integrability of edges under quenched and annealed laws, and the one-point expected gain lemma.
- `Papers/arxiv_2610_18312/EdgeSpeeds.lean`: increment array `edgeIncrementArray`, block independence, Liggett subadditive structure, and existence/almost-sure convergence of asymptotic edge speeds $\alpha(\delta)$ (`edgeSpeedEReal`, `edgeSpeed`, `critEdgeSpeed`).
- `Papers/arxiv_2610_18312/StrictSpeed.lean`: single-line perturbations `envForceGood` / `envForceBad`, pivot lower bound for $\mathbb{E}[\Delta_m r_n] \ge 2(p_G - p_B)$, Russo polynomial derivative identity, homogeneous critical nonnegativity $\alpha_{\mathrm{hom}}(\widetilde{p}_c^{\mathrm{site}}) \ge 0$, and strict speed positivity $\alpha(\delta) \ge 2(p_G - \widetilde{p}_c^{\mathrm{site}})(1 - \delta) > 0$.
- `Papers/arxiv_2610_18312/RenormLattice.lean`: height-indexed open paths, planar crossing and splicing, renormalized lattice geometry (slab height, retained slabs, discarded runs, column spacing, transport and corridor boxes, ladders, renormalized vertex/edge openness), and overlap/disjointness of `corridorRegion`, `edgeRegion`, and `extEdgeRegion`.
- `Papers/arxiv_2610_18312/Reconstruction.lean`: equivalence between vertical crossings and `IsOpenPathInOn`, ladder crossing paths inside $\Lambda_{2k+1}(z)$, and inductive `Nat.rec` reconstruction of an infinite open path on $\widetilde{\mathbb{Z}}^2_+$ from an infinite renormalized open path on $\mathbb{V}$.
- `Papers/arxiv_2610_18312/BoxCrossing.lean`: monotonicity and measurability of renormalization events, exponential upper-tail Chernoff bounds, uniform-in-position supercritical tilted box crossings, double-transport crossing estimates, quenched critical box-crossing lower bounds, and Harris–FKG corridor ladder cost bounds.
- `Papers/arxiv_2610_18312/RenormLocality.lean`: bounded-degree dependency graph `renormEdgeDepGraph` (`renormEdgeDepDeg = 42`), spatial-temporal support locality, block-$\sigma$-algebra measurability, and conditional independence/Bernoulli coupling lemmas.
- `Papers/arxiv_2610_18312/SlabSelection.lean`: favorable slab indicator `isFavorableSlab`, $1$-dependence and Markov bound, Liggett–Schonmann–Stacey slab selection `exists_favorable_slab_selection`, exact geometric law of `discardedRun`, floor-division coupling for the second domination, and joint measurability/Fubini disintegration of infinite renormalized open paths.
- `Papers/arxiv_2610_18312/QuenchedDomination.lean`: conditional Harris–FKG bound, conditional Liggett–Schonmann–Stacey edge domination, corridor-cost splitting, and main quenched first-domination theorem `quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath`.
- `Papers/arxiv_2610_18312/MainTheorem.lean`: `exists_renorm_percolation_pos`, `percolationTheta_pos`, `ae_quenchedMeasure_crit_infinite_pos`, `main_theorem`, and `nonvacuous_intended_domain_main_theorem`.

### Reusable Infrastructure in `PaperLib/`

- `PaperLib/Probability/Ergodic/LiggettSubadditiveBase.lean`, `PaperLib/Probability/Ergodic/LiggettSubadditive.lean`: Liggett's subadditive ergodic theorem under weak stationarity and diagonal block ergodicity, plus strict/infinite/non-ergodic witness arrays (proved under standard Lean axioms).
- `PaperLib/Probability/Percolation/DependentDominationBase.lean`, `PaperLib/Probability/Percolation/DependentDomination.lean`: conditional and unconditional Liggett–Schonmann–Stacey bounded-degree stochastic domination theorems and a $1$-dependent sharpness counterexample (proved under standard Lean axioms).
- `PaperLib/Probability/OrientedPercolation/Defs.lean`, `PaperLib/Probability/OrientedPercolation/Basic.lean`: even space-time lattice $\widetilde{\mathbb{Z}}^2_+$, $\pi/4$-rotation correspondence with $\mathbb{N}^2$, parallelogram box-crossing events, geometric time-layer defect bond percolation, base cases, and sharpness counterexamples (proved under standard Lean axioms).
- `PaperLib/Probability/OrientedPercolation/Pillars.lean`: formal declarations of the two published external theorems above and their `@[megatheorem_corollary]` consequences.

## Correspondence with Source Statements

| Source Section / Statement (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1 (Introduction, coupling, and sandwich domination) | `EnvConfig`, `envMeasure`, `quenchedMeasure`, `CouplingSpace`, `couplingMeasure`, `coupledConfig`, `critConfig`, `percolationTheta` (`Model.lean`) |
| Theorem 1.1 (Main theorem and quenched positivity) | `percolationTheta_pos`, `ae_quenchedMeasure_crit_infinite_pos`, `main_theorem` (`MainTheorem.lean`) |
| Remark 1.2 (Quenched zero–one law) | `ae_quenched_infinite_pos_of_percolationTheta_pos`, `ae_quenched_crit_infinite_pos_of_percolationTheta_pos` (`Model.lean`) |
| Section 2 & Proposition 2.1 (Existence of edge speeds) | `edgeIncrementArray`, `edgeSpeedEReal`, `edgeSpeed`, `edgeSpeed_eq_ciInf`, `ae_tendsto_rightEdgeInt_div`, `ae_tendsto_leftEdgeInt_div` (`EdgeSpeeds.lean`) |
| Proposition 3.1 (Strict positivity of the edge speed) | `two_mul_sub_mul_one_sub_le_critEdgeSpeed`, `critEdgeSpeed_pos` (`StrictSpeed.lean`) |
| Lemma 3.2 (Basic reachability and integrability bounds) | `quenchedMeasure_reachSet_eq_empty`, `quenchedMeasure_real_maxReachInt_le`, `integrable_rightEdgeInt_couplingMeasure` (`BasicLemmas.lean`) |
| Lemma 3.3 (One-point expected gain) | `two_le_integral_csSup_reachSet_sub_of_integrable`, `two_le_integral_maxReachInt_sub` (`BasicLemmas.lean`) |
| Lemma 3.4 (Single-line pivot bound) | `sub_le_couplingMeasure_real_pivot`, `two_mul_sub_crit_le_integral_lineEdgeDiff` (`StrictSpeed.lean`) |
| Remark 3.5 | `two_mul_sub_orientedSiteCritProb_le_one` (`StrictSpeed.lean`) |
| Remark 3.6 (Criticality comparison) | `expectedRightEdge_add_two_mul_le`, `edgeSpeedEReal_add_two_mul_le` (`StrictSpeed.lean`) |
| Section 4 (Geometry and box crossings) | `parallelogramBox`, `vertCrossEvent`, `rightCrossEvent`, `leftCrossEvent` (`Defs.lean` / `Basic.lean`), `mem_vertCrossEvent_of_isOpenPathInOn` (`BoxCrossing.lean`) |
| Proposition 5.1 (Supercritical tilted box crossings) | `exists_tilted_box_vertCrossEvent_gt_uniform`, `exists_crit_tilted_box_vertCrossEvent_gt_uniform` (`BoxCrossing.lean`) |
| Lemma 5.2 (Exponential upper-tail bound) | `exists_maxReachInt_upper_tail_exp`, `exists_crit_maxReachInt_upper_tail_exp` (`BoxCrossing.lean`) |
| Theorem 6.1 & Corollary 6.3 (Critical box-crossing property) | `duminilCopin_tassion_teixeira_critical_box_crossing` (`Pillars.lean`), `exists_crit_box_crossing`, `exists_quenched_box_crossing_ge` (`BoxCrossing.lean`) |
| Lemma 7.1 (Planar crossing and splicing) | `planar_crossing_eq_and_splice`, `planar_crossing_eq_and_splice_in`, `planar_middle_path_meets` (`RenormLattice.lean`) |
| Theorem 7.2 (Oriented percolation with geometric defects) | `hilario_sa_sanchis_teixeira_geometric_defects`, `hilario_sa_sanchis_teixeira_integral_pos` (`Pillars.lean`) |
| Section 7.2.1 & Definition 7.3 (Renormalized lattice) | `slabHeight`, `retainedSlab`, `discardedRun`, `transportBox`, `truncTransportBox`, `corridorBox`, `ladderEvent`, `renormVertexOpen`, `renormEdgeOpen`, `HasInfiniteRenormOpenPath` (`RenormLattice.lean`) |
| Proposition 7.4 (Path reconstruction) | `exists_infinite_cluster_of_hasInfiniteRenormOpenPath_origin` (`Reconstruction.lean`) |
| Lemma 7.5 (Ladder crossing paths) | `exists_isOpenPathInOn_of_mem_ladderEvent`, `ladderEvent_subset_vertCrossEvent_rectBox` (`Reconstruction.lean`) |
| Proposition 7.6 (Percolation of the renormalized model) | `exists_renorm_percolation_pos` (`MainTheorem.lean`) |
| Lemma 7.8 (Disjointness of support regions) | `pairwise_disjoint_corridorRegion`, `disjoint_edgeRegion_corridorRegion_of_ne`, `disjoint_extEdgeRegion_of_sep` (`RenormLattice.lean`) |
| Lemma 7.9 (Corridor ladder cost bound) | `quenchedMeasure_real_ladderEvent_odd_ge`, `exists_quenched_ladderEvent_ge` (`BoxCrossing.lean`) |
| Section 7.2.3 (Slab selection, First & Second domination) | `exists_favorable_slab_selection`, `map_discardedRun_bernoulliHomMeasure`, `integral_quenchedDefectBondMeasure_le_scaled` (`SlabSelection.lean`), `quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath` (`QuenchedDomination.lean`) |

## Verification

```bash
lake build
```
