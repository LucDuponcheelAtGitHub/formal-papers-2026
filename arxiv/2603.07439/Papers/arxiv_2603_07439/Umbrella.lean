module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07439.Defs
public import Papers.arxiv_2603_07439.Forests
public import Papers.arxiv_2603_07439.BergeTaylor
public import Papers.arxiv_2603_07439.UnicyclicSwitches
public import Papers.arxiv_2603_07439.PSwitches
public import Papers.arxiv_2603_07439.PSwitchCharacterization
public import Papers.arxiv_2603_07439.Pseudoforests
public import Papers.arxiv_2603_07439.BipartiteCounterexamples
public import Papers.arxiv_2603_07439.StabilityGeneral
public import Papers.arxiv_2603_07439.StabilityMatchingPath
public import Papers.arxiv_2603_07439.Errata

/-!
# 2-Switch: Transition and Stability on Forests and Pseudoforests (`arXiv:2603.07439v3`)

Root re-export module for the Lean 4 formalization of *2-switch: transition and stability on
forests and pseudoforests* by Victor N. Schvöllner, Adrián Pastine, and Daniel A. Jaume
(`arXiv:2603.07439v3`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers.

## Module overview

- `Papers.arxiv_2603_07439.Defs`: 2-switches, constrained 2-switches (`IsTSwitch`, `IsFSwitch`,
  `IsUSwitch`, `IsPSwitch`), realization graphs ($\mathcal{G}(d)$, $\mathcal{K}(d)$,
  $\mathcal{F}(d)$, $\mathcal{U}(d)$, $\mathcal{P}(d)$), trimmable leaves $\Lambda(G, H)$,
  $\mathrm{Cyc}(G)$, $\mathrm{For}(G)$, cyclicity, stability, interval property, edge-covering
  number $\epsilon(G)$, and path-covering number $\pi(G)$.
- `Papers.arxiv_2603_07439.Forests`: Sections 2 and 3 — t-switch and f-switch characterizations,
  trimmable-leaf lifting, creation of shared leaves, connectedness of $\mathcal{F}(d)$, the
  forest transition algorithm, and the repaired forest
  distance upper bound.
- `BergeTaylor`: Section 1 — Berge's 2-switch theorem and Taylor's constrained 2-switch theorem,
  together
  with connectedness of $\mathcal{G}(d)$, $\mathcal{K}(d)$, and $\mathcal{U}(d)$.
- `Papers.arxiv_2603_07439.UnicyclicSwitches`: Section 4 — cycle/forest decomposition
  ($\mathrm{Cyc}(U)$, $\mathrm{For}(U)$),
  and the u-switch characterization.
- `Papers.arxiv_2603_07439.PSwitches`: Section 5 structural preliminaries — switch inclusions,
  cyclicity $\le 1$, and the forest-edge bridge criterion.
- `Papers.arxiv_2603_07439.PSwitchCharacterization`: Section 5 — full characterization of
  p-switches (`\label{pswitchcaract}` parts (1), repaired (2), and repaired (3)).
- `Pseudoforests`: Section 6 — pseudoforest counting identity, constant invariant $\zeta$,
  reductions to unicyclic graphs and forests, and unconditional connectedness of
  $\mathcal{P}(d)$.
- `BipartiteCounterexamples`: Section 7 and Figures 1–2 — disconnectedness of the bipartite
  and non-bipartite induced subgraphs of $\mathcal{G}(d)$ for all $n \ge 3$ and $k \ge 4$.
- `Papers.arxiv_2603_07439.StabilityGeneral`: Section 8 general stability/interval theory, the
  Figure 3 diameter counterexample, and Subsections 8.2, 8.3, 8.4, and 8.6
  (independence, vertex-covering, clique, domination, component count, and chromatic numbers).
- `Papers.arxiv_2603_07439.StabilityMatchingPath`: Subsections 8.1 and 8.5 — matching number,
  Gallai's identity and edge-covering number, the Bevis–Gutman forest adjacency-rank theorem and
  rank/nullity perturbation, path-covering number, AIM forest zero-forcing
  identity, zero-forcing number, and Z-Grundy domination number.
- `Papers.arxiv_2603_07439.Errata`: compiling counterexample witnesses for the five statement
  discrepancies documented in `README.md#formalization-notes`.

## Source correspondence

Formalizes `arXiv:2603.07439`:
`2-switch__transition_and_stability_on_forests_and_pseudoforests.tex` (`arXiv:2603.07439v3`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2603_07439/Errata.lean` for five
statement discrepancies verified with counterexamples on canonical `SimpleGraph` carriers.
-/

public section

namespace Papers.arxiv_2603_07439

end Papers.arxiv_2603_07439
