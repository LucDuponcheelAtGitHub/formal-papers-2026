# Diamonds Are Forever: Stabilization Semantics for Unrestricted Aggregation and Recursion in Logica (`arXiv:2606.02926`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Skvortsov, Xia, Garg, Bowers, and Ludäscher, *Diamonds Are Forever: Stabilization Semantics for Unrestricted Aggregation and Recursion in Logica* (`arXiv:2606.02926`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

**Scope summary:** All compiled definitions, observations, lemmas, theorems, and corollaries of `main.tex` (including Appendix A syntax) are formalized. Three statements require standard hypotheses omitted in the source text (order-monotonicity in the Section 3.6 observation on inflationary systems, and finiteness of `wfsTrue` / `M` in Theorems `thm:wfs` and `thm:stable`), for each of which we include both a compiling counterexample under standard Lean axioms and the sharp repaired theorem. The literal separate-predicate sine/cosine theorem (`thm:sincos`) is disproved under the paper's per-predicate snapshot rewrite semantics (`sincos_separate_not_omegaLimit`), accompanied by a faithfulness witness (`sincos_separate_reaches_euler_grid`) and a proved coupled-predicate version (`sincos_coupled_omegaLimit`).

## Source & Attribution

- **Title**: *Diamonds Are Forever: Stabilization Semantics for Unrestricted Aggregation and Recursion in Logica*
- **Author(s)**: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg, Shawn Bowers, Bertram Ludäscher
- **Copyright**: Copyright © 2026 Evgeny Skvortsov, Yilin Xia, Ojaswa Garg, Shawn Bowers, Bertram Ludäscher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02926 (`arXiv:2606.02926`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Inflationary vs. order-monotone systems (`main.tex:469-478`, `arXiv:2606.02926`):**
   Definition `def:monotonic-nmfs` defines a nonmonotonic formal system to be *monotonic* if every rewrite rule is inflationary (`T ⊆ w(T)` for all states `T`), and the unlabeled Observation at `main.tex:474-478` states that in such a system `A ⊩ ◇t ↔ A ⊩ □◇□ t`. Under inflationarity alone, `A ⊩ ◇t` is equivalent to `A ⊩ ◇□ t` (`NMFS.obs_inflationary_diamond_iff_diamond_box`), but not to `A ⊩ □◇□ t`: `Papers.arxiv_2606_02926.obs_monotonic_counterexample` exhibits a 2-atom finite globally inflationary system where `A ⊩ ◇0` holds while `A ⊩ □◇□ 0` fails (due to non-monotone mutual exclusion between rules). Adding order-monotonicity (`NMFS.IsOrderMonotone`) or confluence (`NMFS.IsConfluent`) yields the exact equivalence (`NMFS.obs_monotonic_iff`, `NMFS.obs_monotonic_iff_of_isConfluent`), and positive Datalog programs satisfy both conditions unconditionally (`PositiveDatalogProgram.cor_datalog`).

2. **Separate-predicate sine/cosine Euler program (`thm:sincos`, `main.tex:257-261, 693-705`, `arXiv:2606.02926`):**
   Under the per-predicate snapshot semantics of Definition `def:logica-system`, updating `S` and `C` via separate rules `w_S` and `w_C` allows the Opponent on Turn 3 to advance `L` until `dt' = 1 / L'` is smaller than `1/2` and smaller than every positive spacing `|t₁ - t₂|` in `C(T)`, apply `w_Infinitesimal`, then `w_S` (shifting all nonzero timestamps of `S` off the domain of `C`), and then `w_C` (collapsing `C` to timestamps in `{0, dt'}`). Thus `C(2π, cos 2π)` stays at Euclidean distance `≥ 1` from every output atom, disproving the literal claim even when the diverging counter `L` is projected out (`Papers.arxiv_2606_02926.sincos_separate_not_omegaLimit`). Faithfulness of the encoding is witnessed by `Papers.arxiv_2606_02926.sincos_separate_reaches_euler_grid` (reaching the exact Euler grid for every `L₀ ≥ 1`). When `S` and `C` are updated jointly as a single vector-valued predicate `SC(t) = (s, c)` and convergence is measured on the `SC` output projection, uniform variable-step Euler convergence holds and yields `(sin, cos)` on `[0, 2π]` as an `ω`-limit interpretation (`Papers.arxiv_2606_02926.sincos_coupled_omegaLimit`). Similarly, for the Leibniz `π` program (`main.tex:249-251, 691`), convergence holds on the `Pi`-predicate output projection (`pi_program_omegaLimit`), since the auxiliary counter `L()` increases without bound.

3. **Finiteness condition in Well-Founded Semantics compatibility (`thm:wfs`, `main.tex:927-941`, `arXiv:2606.02926`):**
   Because derivations in Definition `def:derivation-nm` are finite sequences of single-atom rewrites, reaching the state `T_WFS = wfsTrue` requires `wfsTrue` to be finite. Over an infinite Herbrand base, `Papers.arxiv_2606_02926.thm_wfs_infinite_counterexample` constructs a 5-rule normal logic program (`a(0). a(s(X)) :- a(X). b(X) :- not a(X). bad :- b(X). bad :- bad.`) in which `bad` is WFS-false yet is a DO theorem. Assuming `P.wfsTrue.Finite` (in particular `[Finite H]`), the full compatibility theorem holds (`NormalProgram.thm_wfs`, `NormalProgram.thm_wfs_finite`).

4. **Finiteness condition in Stable Model compatibility (`thm:stable`, `main.tex:951-971`, `arXiv:2606.02926`):**
   Every stable model `M` satisfies `w_a(M) = M` unconditionally (`NormalProgram.isStableModel_groundRewrite_eq`), but to be a derivation state (and thus a fixpoint/static interpretation per Definitions `def:fixpoint` and `def:static-interp`), `M` must be finitely reachable from the facts. On infinite Herbrand bases, `Papers.arxiv_2606_02926.thm_stable_infinite_counterexample` exhibits a program whose unique stable model is infinite and therefore not a derivation state. Assuming `M.Finite` (in particular `[Finite H]`), every stable model is a fixpoint and static interpretation (`NormalProgram.thm_stable`, `NormalProgram.thm_stable_finite`).

## Modules and Main Declarations

| Module | Source section | Key declarations |
| :--- | :--- | :--- |
| `FormalSystems` | §§2, 3.1–3.5, App. A | `FormalSystem.theorems_eq_lfp`, `NMFS`, `NMFS.theorem_defence_game`, `NMFS.truth_conjunction`, `LogicaProgramSpec`, `LogicaProgram` |
| `Modality` | §3.6, Fig. 1 | `ModalStatement`, `NMFS.modalSat_iff_cslib`, `NMFS.kripkeFrame_s4_axioms`, `NMFS.obs_bdb`, `s4_modality_collapse`, `s4_modality_hasse`, `obs_monotonic_counterexample`, `NMFS.obs_monotonic_iff`, `PositiveDatalogProgram.cor_datalog`, `cor_datalog_witness` |
| `Interpretations` | §§4.1–4.4 | `NMFS.theorem_static_sync_general`, `NMFS.theorem_static_sync`, `NMFS.obs_fixpoint_is_interpretation`, `NMFS.observe_static_in_dramatic`, `NMFS.obs_irreducible_characterizes`, `NMFS.obs_irreducible_dramatic`, `NMFS.obs_finite_irreducible`, `leftRight_static_without_irreducibleTruth`, `NMFS.obs_omega_limit_unique`, `NMFS.obs_omega_limit_dramatic_tendsto`, `TypedHerbrandSchema.embedding`, `hausdorffEMetricSpace` |
| `PageRankLimit` | §4.3 (`thm:pagerank`, `π`) | `thm_pagerank`, `thm_pagerank_twoPage_witness`, `pi_program_omegaLimit` |
| `SinCosRefutation` | §4.3 (`thm:sincos`, disproof) | `sincos_separate_reaches_euler_grid`, `sincos_separate_not_omegaLimit` |
| `SinCosCoupled` | §4.3 (`thm:sincos`, coupled repair) | `sincos_coupled_omegaLimit` |
| `LogicPrograms` | §5 (`thm:wfs`, `thm:stable`, Fig. 4) | `NormalProgram.groundNMFS`, `NormalProgram.thm_wfs`, `thm_wfs_infinite_counterexample`, `NormalProgram.thm_stable`, `thm_stable_infinite_counterexample`, `fig4_selfDefeating_separation`, `winMove_wfs_stable_witness` |

## Upstream Reuse

- `Cslib.Logics.Modal.Unimodal.Basic` (`Cslib.Frame.ofRelation`, `Cslib.Logic.Modal.Unimodal.Model`, `Cslib.Logic.Modal.Satisfies.unimodal_{k,t,four}`) for the S4 Kripke frame bridge.
- `Cslib.Logics.Kleene.Basic` (`Cslib.Logic.Kleene.Value`) for three-valued Well-Founded Semantics truth values.
- `Mathlib.Order.FixedPoints` (`OrderHom.lfp`, `OrderHom.gfp`), `Mathlib.Topology.MetricSpace.Closeds` (`TopologicalSpace.Compacts`), `Mathlib.Analysis.InnerProductSpace.PiL2` (`EuclideanSpace`), and `Mathlib.Analysis.Real.Pi.Leibniz` (`Real.tendsto_sum_pi_div_four`).
