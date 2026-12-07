# Stochastic Sandpiles with Uniform Toppling Rule on the Line

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stochastic Sandpiles with Uniform Toppling Rule on the Line* by
David Beck-Tiefenbach and Robin Kaiser (`arXiv:2603.16304`).

## Formalization Notes

- **Source paper**: David Beck-Tiefenbach and Robin Kaiser, *Stochastic Sandpiles with Uniform
  Toppling Rule on the Line*, `arXiv:2603.16304` (`paper.tex`,
  CC BY 4.0).

None.

## Source & Attribution

- **Title**: *Stochastic Sandpiles with Uniform Toppling Rule on the Line*
- **Author(s)**: David Beck-Tiefenbach, Robin Kaiser
- **Copyright**: Copyright © 2026 David Beck-Tiefenbach, Robin Kaiser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16304 (`arXiv:2603.16304v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all definitions, intermediate lemmas, propositions,
  corollaries, and Theorem 1.1 (`(USS1)`, `(USS2)`, `(USS3)`) across Sections 1–4 of
  `paper.tex`, including existence and uniqueness of the stationary
  distribution `μ^{stoch}_{a,b}` on finite integer intervals `[[a, b]]` (`a < 0 < b`) and its
  uniform weak infinite-volume limit `δ_{𝟙_ℤ}` as `a_n → -∞` and `b_n → +∞`.
- **Open questions in Section 5**: Section 5 (`Conclusion`) of the paper discusses numerical
  simulations and four open research conjectures concerning general graphs, two-dimensional boxes,
  and single-source sandpiles on `ℤ`; these open conjectures are not part of the proved results of
  the paper.

## Module Map

- `Papers/arxiv_2603_16304.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv_2603_16304/Defs.lean` — Finite integer intervals `[[a, b]]`, sandpile
  configurations, odometers, Dirac deltas, stability predicates, and the uniform toppling law `L_v`.
- `Papers/arxiv_2603_16304/Abelian.lean` — Deterministic stack execution, mass conservation,
  Diaconis–Fulton Abelian Least-Action theorem, and Lyapunov potential.
- `Papers/arxiv_2603_16304/Stabilization.lean` — Product probability space `StackSpace a b` with
  i.i.d. uniform toppling instructions, random unstable-site selection, Lemma 2.1 (almost-sure
  termination of stabilization), and measurable stabilized configuration `stabilizeConfig`.
- `Papers/arxiv_2603_16304/Subsegment.lean` — Pathwise and distributional sub-segment stabilization
  factorization and spatial translation invariance between `C_n = [[1, n]]` and `[[a, b]]`.
- `Papers/arxiv_2603_16304/Trichotomy.lean` — Shifted prefix-sum `{0, 1}`-invariant, exact
  trichotomy for stabilizing `𝟙_{[[a, b]]} + δ_k`, absorbing-hole property for
  `𝟙_{[[a, b]]} - δ_j + δ_i`, and closure of recurrent configurations.
- `Papers/arxiv_2603_16304/Symmetry.lean` — First-toppling independence/factorization and spatial
  reflection invariance on `[[a, b]]`.
- `Papers/arxiv_2603_16304/MarkovChain.lean` — Stochastic sandpile Markov kernel `sandpileKernel`,
  path law `sandpileChainLaw`, exact characterization of recurrent states as `R_{a,b}`, finite
  stationary balance equations, and translation invariance.
- `Papers/arxiv_2603_16304/GamblersRuin.lean` — Sandpile Gambler's Ruin exit probabilities
  `sgrLeft`, `sgrRight`, `sgrBoth`, recurrence relation (Lemma 3.1), uniqueness and closed-form
  formulas (Proposition 3.1), and summation identities.
- `Papers/arxiv_2603_16304/Concentration.lean` — Transition probabilities to the full configuration
  (Lemma 3.2) and stationary probability `1 / 2 + 1 / (2 * (n + 1))` of `𝟙_{C_n}`
  (Proposition 3.3).
- `Papers/arxiv_2603_16304/HoleProbabilities.lean` — Hole probabilities `holeProb`, bulk and
  boundary recurrence relations (Lemma 4.1), and uniformity of the hole location
  (Proposition 4.1).
- `Papers/arxiv_2603_16304/VacantTransitions.lean` — Transition probabilities to single-vacancy
  configurations (Corollary 4.2) and uniform stationary probability `1 / (2 * (n + 1))` on
  single-vacancy configurations (Proposition 4.3).
- `Papers/arxiv_2603_16304/InfiniteVolume.lean` — Construction and uniqueness of
  `stationaryMeasure`, cylinder marginal convergence to `δ_{𝟙_ℤ}`, and Theorem 1.1 (`(USS1)`,
  `(USS2)`, `(USS3)`).

## Theorem & Result Correspondence

| Paper Reference (`paper.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_16304.*`) |
|:--- |:--- |
| Theorem 1.1 | `thm_main` |
| Theorem 1.1 `(USS1)` | `thm_main_USS1`, `stationaryMeasure_real_fullStable` |
| Theorem 1.1 `(USS2)` | `thm_main_USS2`, `stationaryMeasure_real_vacantStable` |
| Theorem 1.1 `(USS3)` | `thm_main_USS3`, `tendsto_stationaryMeasure_cylinder` |
| Section 2, Uniform Toppling Rules | `TopplingDir`, `topplingDirPMF`, `topplingDirMeasure`, `uniformTopplingLaw` |
| Lemma 2.1 | `lemma_stabilization_well_defined` |
| Section 2, Abelian Property of Topplings | `abelian_least_action`, `stabilizeState_eq_of_isStabilizingFrom`, `stabilizeState_eq_of_subsegment` |
| Section 2, Recurrent Set `R_{a,b}` & Markov Chain | `recurrentSet`, `sandpileKernel`, `sandpileChainLaw`, `isRecurrent_iff_mem_recurrentSet`, `stationaryMeasure`, `invariant_stationaryMeasure`, `unique_stationaryMeasure` |
| Section 2, Infinite Volume Limit Definition | `ZConfig`, `fullZConfig`, `diracFullZConfig`, `TendstoUniformWeak` |
| Section 3.1, Sandpile Gambler's Ruin Probabilities | `sgrLeft`, `sgrRight`, `sgrBoth` |
| Lemma 3.1 | `lemma_sgr_recurrence` |
| Proposition 3.1 | `prop_sgr`, `prop_sgr_left`, `prop_sgr_right`, `prop_sgr_both` |
| Lemma 3.2 | `lemma_transition_to_full`, `lemma_transition_to_full_vacant`, `lemma_transition_to_full_self` |
| Proposition 3.3 | `prop_concentration_on_full` |
| Section 4.1, Hole Probability Definition | `holeProb` |
| Lemma 4.1 | `lemma_hole_recurrence_bulk`, `lemma_hole_recurrence_boundary_lt`, `lemma_hole_recurrence_boundary_eq`, `lemma_hole_recurrence_boundary` |
| Proposition 4.1 | `prop_hole_uniformity`, `prop_hole_uniformity_div`, `prop_hole_uniformity_formula` |
| Corollary 4.2 | `cor_hole_transitions`, `cor_hole_transitions_from_full`, `cor_hole_transitions_vacant_ne`, `cor_hole_transitions_vacant_self` |
| Proposition 4.3 | `prop_vacant_stat` |
