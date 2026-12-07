# Online Bisection with Ring Demands (`arxiv-2602.10337`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Mateusz Basiak, Marcin Bienkowski, Guy Even, and
Agnieszka Tatarczuk, *Online Bisection with Ring Demands* (`arXiv:2602.10337`), proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Online Bisection with Ring Demands*
- **Author(s)**: Mateusz Basiak, Marcin Bienkowski, Guy Even, Agnieszka Tatarczuk
- **Copyright**: \Copyright{Mateusz Basiak, Marcin Bienkowski, Guy Even and Agnieszka Tatarczuk}
- **Source**: https://arxiv.org/abs/2602.10337 (`arXiv:2602.10337v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The paper studies the online bisection problem on $n$ nodes (even $n \ge 2$) when all communication
requests are edges of a cycle $C_n = \mathbb{Z}/n\mathbb{Z}$, proving that for every
$\varepsilon \in (0, 1/2]$ there exists a $(3/2 + \varepsilon)$-augmented,
$O(\varepsilon^{-3} \cdot \log^2 n)$-competitive randomized online algorithm against any
$1$-balanced offline schedule $\mathrm{OPT}$.

The formalization directly builds on upstream libraries:

- **`CslibFrontier.DataStructure.Online.Basic`** (`Cslib.DataStructure.Online.Problem`,
  `Problem.ValidSchedule`, `Problem.scheduleCost`): models `onlineBisectionProblem n α`.
- **`CslibFrontier.DataStructure.Online.Behavioral`** (`Cslib.DataStructure.Online.BehavioralStrategy`,
  `BehavioralStrategy.expectedCost`): packages the online randomized algorithm in
  `thm_online` and `col_main` as a genuine behavioral randomized online strategy against an
  oblivious adversary.
- **`CslibFrontier.Probability.PMF`** & **`CslibFrontier.Probability.PMF.Expect`**
  (`uniformOfFintype`, `tsum_map_mul`, `tsum_bind_mul`): used for the discrete-grid FRT $8$-HST
  distribution and expected-cost decompositions.
- **`Mathlib`**: `ZMod n`, `Finset`, `Equiv.Perm`, `MetricSpace`, `PMF`, and real logarithms.

## Module Architecture

Root entrypoint: `Papers/arxiv_2602_10337.lean` (namespace `Papers.arxiv_2602_10337`).

| Module | Contents |
| :--- | :--- |
| `CycleBisection.lean` | $n$-cycle $2$-coloring model (`Coloring n`), cut-edge sets (`cutEdges`), clockwise/shorter arcs (`cwArc`, `shortArc`), $\alpha$-balance (`IsBalanced`), `obs_arc_coloring`, hit/recoloring costs, `onlineBisectionProblem`, and $\mathcal{A}^k_\alpha$ schedules (`InRestrictedSpace`, `classScheduleCost`, `IsValidClassSchedule`). |
| `Rebalancing.lean` | Clockwise cut-edge sorting (`sortedCutEdges`), iterative arc-removal procedure (`rebalanceStep`, `globalRebalance`, `rebalanceColoring`), and Lemma `lem_rebalancing`. |
| `OfflineStep.lean` | Cut-edge invariants (`MaintainsCutInvariants`), green-sector potential (`potential`), `lem_potential_min_recolor`, single-step update (`offSingleStep`), case lemmas (`lem_case1`, `lem_case2`, `lem_case3`), and Corollary `cor_step`. |
| `OfflineRatio.lean` | Phase lower bounds (`lem_lb_potential`, `lem_opt_lb`), incomplete-phase witness (`lem_opt_lb_incomplete_phase_counterexample`), full offline algorithm (`optimalOfflineAlg`), and Theorem `thm_offline`. |
| `HST.lean` | Rooted $\tau$-separated hierarchically well-separated trees (`HST`), leaf sets/counts, structural well-formedness (`IsWellFormed`, `IsTauSeparated`), and ultrametric distance (`hstDist`). |
| `FRT.lean` | Self-contained discrete-grid Fakcharoenphol–Rao–Talwar $8$-HST probabilistic embedding (`frtPMF`, `frtPMF_valid`, `frtPMF_expected_stretch` with stretch $20(1 + \ln |\mathcal{S}|)$). |
| `StarPotentials.lean` | Unfair-star parameters (`StarData`), shifted-entropy Bregman divergence (`bregman`), logarithmic movement potentials (`psiPot`, `psiPotShift`), and stored excess potential (`excessPot`). |
| `UnfairStar.lean` | Discrete-time unfair-star proximal Bregman mirror descent (`proxStep`), sub-step splitting (`proxIterate`, `starStep`), and master one-step potential inequality (`starStep_spec`). |
| `HstMts.lean` | Recursive fractional HST-MTS state (`HSTState`), step update (`hstStep`), exact recursive $\ell_1$ tree coupling (`hstCoupling`), unified tree potential (`totalPot`), fixed-$8$-HST $256(1+\ln|\mathcal{S}|)$-competitiveness, and unconditional Bubeck–Cohen–Lee–Lee [SODA 2019] finite-MTS theorems (`bubeck_mts_competitive`, `bubeck_mts_competitive_log_sq`). |
| `OnlineAlgorithm.lean` | Restricted metric space (`RestrictedState`), cardinality bounds $2 \le |\mathcal{S}| \le n^{5k}$, behavioral randomized online strategy (`onlineBisectionStrategy`), Theorem `thm_online`, Corollary `col_main`, and non-vacuity witnesses (`witness_lem_rebalancing`, `witness_col_main`). |

## Mapping from Source Paper to Lean Declarations

All line numbers refer to `main.tex` (`arXiv:2602.10337`).

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2602_10337.*`) | Module |
| :--- | :--- | :--- |
| Lemma `lem:rebalancing` (`main.tex:244-247`) | `lem_rebalancing`, `rebalanceColoring_spec` | `Rebalancing.lean` |
| Theorem `thm:offline` (`main.tex:255-258`) | `thm_offline` (exact bound $(3k+1)\mathrm{OPT}(\sigma) + \frac{3}{2}n$) | `OfflineRatio.lean` |
| Theorem `thm:online` (`main.tex:264-268, 926-932`) | `thm_online` (explicit ratio $4608000 \cdot k^2 (\ln n)^2$) | `OnlineAlgorithm.lean` |
| Corollary `col:main` (`main.tex:270-289`) | `col_main` (explicit ratio $147456000 \cdot \varepsilon^{-3} (\ln n)^2$) | `OnlineAlgorithm.lean` |
| Definition `def:cut-invariants` (`main.tex:300-306`) | `MaintainsCutInvariants` | `OfflineStep.lean` |
| Definition `def:potential` (`main.tex:361-370`) | `greenSectors`, `potential` | `OfflineStep.lean` |
| Unnumbered Lemma (`main.tex:426-428`) | `lem_potential_min_recolor` | `OfflineStep.lean` |
| Observation `obs:arc_coloring` (`main.tex:444-447`) | `obs_arc_coloring` | `CycleBisection.lean` |
| Lemma `lem:case1` (`main.tex:491-497`) | `lem_case1` | `OfflineStep.lean` |
| Lemma `lem:case2` (`main.tex:585-591`) | `lem_case2` | `OfflineStep.lean` |
| Lemma `lem:case3` (`main.tex:679-684`) | `lem_case3` | `OfflineStep.lean` |
| Corollary `cor:step` (`main.tex:819-825`) | `cor_step` | `OfflineStep.lean` |
| Lemma `lem:lb_potential` (`main.tex:833-837`) | `lem_lb_potential` | `OfflineRatio.lean` |
| Lemma `lem:opt_lb` (`main.tex:854-862`) | `lem_opt_lb` (completed phases; see Formalization Notes) | `OfflineRatio.lean` |
| Cited Bubeck–Cohen–Lee–Lee [SODA 2019] (`main.tex:931`) | `bubeck_mts_competitive`, `bubeck_mts_competitive_log_sq` | `HstMts.lean` |

## Formalization Notes

### Phase-termination condition in Lemma `lem:opt_lb` (`main.tex:854-862`, `arXiv:2602.10337`)

In `main.tex` (lines 854–862, `arXiv:2602.10337`), Lemma
`lem:opt_lb` states that for every phase $p$,
$\mathrm{MC}_{\mathrm{OFF}}(p) + \Delta_p \phi \ge n / (2k)$. The accompanying proof
(`main.tex:859-885`) relies on the fact that global rebalancing is triggered at the end of phase
$p$, i.e., that the intermediate coloring of $\mathrm{OFF}$ ceases to be $(3/2 + 1/k)$-balanced.
This holds for every *completed* phase, whereas the final phase of an input sequence $\sigma$ may
end without triggering global rebalancing.

For an incomplete final phase where no rebalancing occurs, the literal lower bound $n/(2k)$ need
not hold: for instance, on $n = 4$ and $k = 3$ with $\mathrm{OFF} = \mathrm{OPT}$ equal to a
$1$-balanced coloring and zero moves, all standing invariants hold yet
$\mathrm{MC}_{\mathrm{OFF}}(p) + \Delta_p \phi = 0 < 4 / (2 \cdot 3) = 2/3$. This boundary
witness is formally certified under standard Lean axioms by
`Papers.arxiv_2602_10337.lem_opt_lb_incomplete_phase_counterexample` (`OfflineRatio.lean`).

In the formalization:

1. `Papers.arxiv_2602_10337.lem_opt_lb` (`OfflineRatio.lean`) states and proves the sharp bound
   under the explicit rebalancing-trigger hypothesis `¬ IsBalanced (3/2 + 1/k) off_e` (satisfied by
   every completed phase).
2. `Papers.arxiv_2602_10337.thm_offline` (`OfflineRatio.lean`) holds unconditionally for every
   input sequence $\sigma$ as stated in the paper: because the final incomplete phase triggers no
   rebalancing, it incurs no extra rebalancing cost $n$ and is bounded directly by the per-step
   amortization `cor_step` without invoking `lem_opt_lb`.

### Explicit Constants and Unconditional MTS Engine

Where the paper states asymptotic $O(\cdot)$ bounds, the Lean statements prove explicit universal
constants:

- `thm_offline`: exact bound $(3k + 1) \cdot \mathrm{OPT}(\sigma) + \frac{3}{2} n$.
- `thm_online`: explicit competitive ratio $4608000 \cdot k^2 (\ln n)^2$ against every offline
  schedule in $\mathcal{A}^k_\alpha$, accounting for both the state-space bound
  $|\mathcal{S}(n, k, \alpha)| \le n^{5k}$ and the exact factor-of-$2$ equivalence between
  hit-before-move bisection costs and move-before-hit MTS costs (`hitCost_le_add_recolorCost`).
- `col_main`: explicit competitive ratio $147456000 \cdot \varepsilon^{-3} (\ln n)^2$ for a
  $(3/2 + \varepsilon)$-augmented behavioral randomized online strategy against every $1$-balanced
  offline schedule $\mathrm{OPT}$.
- Rather than postulating the Bubeck–Cohen–Lee–Lee [SODA 2019] finite-MTS theorem as an external
  axiom, modules `HST.lean`, `FRT.lean`, `StarPotentials.lean`, `UnfairStar.lean`, and
  `HstMts.lean` give a complete, self-contained proof (`bubeck_mts_competitive`,
  `bubeck_mts_competitive_log_sq`) under standard Lean axioms.
