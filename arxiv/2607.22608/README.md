# Learnable Predictions Need Not Be Actionable: Proper Repair Dimension for Online Buying

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yushan Li, *Learnable Predictions Need Not Be Actionable: Proper Repair Dimension for Online Buying* (`arXiv:2607.22608v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Learnable Predictions Need Not Be Actionable: Proper Repair Dimension for Online Buying*
- **Author(s)**: Yushan Li
- **Copyright**: Copyright © 2026 Yushan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22608v1 (`arXiv:2607.22608v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2607_22608`, exported through `Papers/arxiv_2607_22608.lean`. The formalization reuses `Cslib` and `CslibFrontier` online-learning carriers (`ConceptClass`, `versionSpace`, `Realizable`, `consistent`, `HasMistakeTree`, `littlestoneDim`, `littlestoneDim_univ`, `littlestoneDim_le_log_card`) and `Mathlib`'s `IsUpperSet`, `Finset`, `EReal`, and `Nat.log`.

- `Papers/arxiv_2607_22608/ProperRepair.lean`: Section 2 (`sec:prd`) — version-space restrictions, legal eliminations `E(V, h)`, proper repair dimension `D(V, h)`, `D(V)`, and `PRD(H)`, restriction and pair monotonicity, the Bellman strategy, and the exact characterization theorem.
- `Papers/arxiv_2607_22608/LittlestoneGap.lean`: Section 3 (`sec:ldim`) — recursive Littlestone dimension `Ldim(V)`, equivalence with `CslibFrontier`'s `littlestoneDim`, comparison bounds `Ldim(H) ≤ PRD(H) ≤ |H| - 1`, exact evaluation for the full class `C_d` and universal coordinate class `U_n`, and the exponential gap for `U_{2^d}`.
- `Papers/arxiv_2607_22608/OnlineBuying.lean`: Section 4 (`sec:buying-gap`) and Definition 5.1 — monotone online buying problems, induced unit-cost actionable buying instances, deterministic proper actionable algorithms, `uOPT = 1`, exact optimal cost `1 + PRD(H)`, and the `2^d` versus `d` learnability-actionability separation.
- `Papers/arxiv_2607_22608/ComponentTransfer.lean`: Section 5 (`sec:transfer`) — componentized actionable prediction classes, Bellman-compatible service, Bellman stage repair, service-failure accounting, the PRD load bound, scale distortion, PRD-load congestion, the PRD transfer theorem, the uniform exact-service corollary, and a concrete multi-component non-vacuity witness.

## Results Covered

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_22608.*`) | Summary |
| :--- | :--- | :--- |
| Definition 2.1 (`main.tex:156`) | `ProperRepairStrategy`, `repairCount`, `consistent` | Realizable version spaces and proper repair process |
| Definition 2.2 (`main.tex:178`) | `legalEliminations`, `repairDim`, `pairRepairDim`, `prd` | Legal eliminations `E(V, h)` and `PRD(H) = D(H)` |
| Lemma 2.3 (`lem:restriction`, `main.tex:203`) | `repairDim_restrict_le` | `D(V_{x, b}) ≤ D(V)` for nonempty one-step restrictions |
| Lemma 2.4 (`lem:pair-monotone`, `main.tex:249`) | `pairRepairDim_restrict_self_le` | `D(V_{x, h(x)}, h) ≤ D(V, h)` for `h ∈ V` |
| Theorem 2.5 (`thm:exact-prd`, `main.tex:279`) | `exact_proper_repair_characterization`, `repairCount_bellmanStrategy_le`, `exists_realizable_repairCount_ge` | `optimalRepairCount H = PRD(H)` |
| Definition 3.1 (`main.tex:335`) | `recursiveLdim`, `natCast_recursiveLdim_eq_littlestoneDim` | Recursive `Ldim(V)` and equality with `CslibFrontier` `littlestoneDim` |
| Theorem 3.2 (`thm:ldim-prd`, `main.tex:350`) | `ldim_le_prd_le_card_sub_one`, `littlestoneDim_le_prd` | `Ldim(H) ≤ PRD(H) ≤ |H| - 1` |
| Theorem 3.3 (`thm:full-class`, `main.tex:408`) | `fullClass`, `full_class_equality` | `Ldim(C_d) = PRD(C_d) = d` |
| Theorem 3.4 (`thm:universal-coordinate`, `main.tex:450`) | `universalClass`, `universal_coordinate_class` | `PRD(U_n) = n - 1` and `Ldim(U_n) = ⌊log₂ n⌋` for `n ≥ 1` |
| Corollary 3.5 (`cor:exp-gap`, `main.tex:543`) | `exponential_gap`, `littlestoneDim_universalClass_pow` | `Ldim(U_{2^d}) = d` and `PRD(U_{2^d}) = 2^d - 1` |
| Definition 4.1 (`main.tex:558`) | `inducedBuyingProblem` | Unit-cost monotone online buying instance from `H` |
| Definition 4.2 (`main.tex:578`) | `ProperActionableAlgorithm`, `buyingCost`, `optimalBuyingCost` | Deterministic proper actionable algorithms and union cost |
| Theorem 4.3 (`thm:buying-gap`, `main.tex:611`) | `proper_actionable_buying_cost_eq`, `inducedTerminalBenchmark_eq_one` | `uOPT = 1` and `optimalBuyingCost H = 1 + PRD(H)` |
| Corollary 4.4 (`cor:learnable-not-actionable`, `main.tex:666`) | `learnable_predictions_need_not_be_actionable` | `U_{2^d}` has `uOPT = 1`, `Ldim = d`, and optimal cost `2^d` |
| Definition 5.1 (`main.tex:685`) | `MonotoneBuyingProblem`, `MonotoneBuyingProblem.setCost` | Finite resource set, positive costs, upward-closed `Serve(r)` |
| Definition 5.2 (`main.tex:697`) | `ComponentizedClass`, `ComponentRequest`, `compVersionSpace`, `ValidExecution` | Componentized classes and valid executions |
| Definition 5.3 (`main.tex:722`) | `servingSet`, `bellmanMinimizers`, `BellmanCompatibleService` | Serving set `G_i^t` and Bellman-compatible service |
| Definition 5.4 (`main.tex:733`) | `BellmanTieBreaker`, `bellmanLive`, `bellmanBought`, `finalBought`, `activationCount`, `serviceFailureCount` | Bellman stage repair and service-failure count `I_i` |
| Theorem 5.6 (`thm:load`, `main.tex:762`) | `componentLoad`, `prd_load_bound` | `activationCount tb i ≤ 1 + PRD(H_i) + I_i` |
| Definition 5.7 (`main.tex:831`) | `terminalSelectors`, `terminalBenchmark` | Terminal deduplicated benchmark `uOPT_C` in `EReal` |
| Definition 5.8 (`main.tex:842`) | `HasScaleDistortion`, `maxScaleDistortion` | Component scale distortion `(α_i, λ_i)` and `λ = max_i λ_i` |
| Definition 5.9 (`main.tex:857`) | `prdLoadCongestion`, `unweightedOverlap` | PRD-load congestion `Γ_D` and unweighted overlap `Γ_0` |
| Theorem 5.10 (`thm:transfer`, `main.tex:874`) | `prd_transfer_theorem`, `prd_transfer_le_selector` | `cost ≤ λ · Γ_D · uOPT_C` |
| Corollary 5.11 (`cor:uniform`, `main.tex:929`) | `ExactService`, `uniform_corollary` | `I_i = 0` and `cost ≤ λ · (1 + D) · Γ_0 · uOPT_C` |

## Formalization Notes

- **Standing nonemptiness convention**: Throughout Sections 2–4 of `arXiv:2607.22608v1`, finite binary concept classes `H ⊆ {0, 1}^X` are implicitly assumed nonempty (as reflected in Definition 2.1 requiring every version space `V_t`, including `V_0 = H`, to be nonempty). Theorems whose statements require at least one realizable sequence (`exact_proper_repair_characterization`, `proper_actionable_buying_cost_eq`, and the adversarial lower bounds) carry the explicit hypothesis `hH : H.Nonempty`.
- **Extended-real terminal benchmark**: Following Definition 5.7, `terminalBenchmark` takes values in `EReal`, returning `⊤` (`+∞`) when some terminal version space is empty and the exact real minimum over terminal selectors otherwise.
- **Arbitrary tie-breaking in Bellman stage repair**: Definition 5.4 allows any choice from `G_i^t ∩ argmin_{h ∈ V_i^t} D(V_i^t, h)` at each activation. The structure `BellmanTieBreaker` captures every such valid tie-breaking rule (and `nonempty_bellmanTieBreaker_iff` proves its existence is equivalent to `BellmanCompatibleService`), so `prd_load_bound`, `prd_transfer_theorem`, and `uniform_corollary` hold uniformly for all valid executions of Bellman stage repair.
- **Non-vacuity**: `component_transfer_nonvacuity_witness` constructs a concrete two-component instance over three resources with distinct non-unit costs `(2, 3, 5)`, nontrivial shared-resource overlap (`Γ_0 = 2`), nontrivial concept classes (`PRD = 1`), and `λ > 1`, jointly satisfying all hypotheses of Theorems 5.6, 5.10, and Corollary 5.11.
