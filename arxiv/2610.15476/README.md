# Representation Theorems for Actual Powers over Two-Agent General Concurrent Game Frames

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zixuan Chen, Fengkui Ju, and Thomas Ågotnes**, *"Representation Theorems for Actual Powers over Two-Agent General Concurrent Game Frames"*, `arXiv:2610.15476` (published in *Electronic Proceedings in Theoretical Computer Science* 454, 2026, pp. 67–83).

## Source & Attribution

- **Title**: *Representation Theorems for Actual Powers over Two-Agent General Concurrent Game Frames*
- **Author(s)**: Zixuan Chen, Fengkui Ju, Thomas Ågotnes
- **Copyright**: © Z. Chen, F. Ju & T. Ågotnes (Copyright © 2026 Zixuan Chen, Fengkui Ju, Thomas Ågotnes; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15476 (`arXiv:2610.15476v1`); DOI: https://doi.org/10.4204/EPTCS.454.6; *EPTCS* 454, 2026, pp. 67–83.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source paper. Mathematical definitions, examples, facts, theorems, and proofs have been translated and verified in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, example, structural fact, theorem, and concluding remark in `arXiv:2610.15476` (Sections 1–5) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external pillar assumptions, and zero open-conjecture hypotheses:

1. **Action frames, alpha powers, actual powers, and actual neighborhood frames (Section 2)**:
   Coalitions (`Set AG`), joint actions (`JointAction`), restriction and disjoint union of joint actions, action frames (`ActionFrame`), safety (`ActionFrame.IsSafe`), tightness (`ActionFrame.IsTight`), alpha powers (`ActionFrame.IsAlphaPower`, `ActionFrame.alphaEff`) and their upward closure, actual powers (`ActionFrame.IsActualPower`, `ActionFrame.actualEff`), actual neighborhood frames (`ActualNeighborhoodFrame`), frame-level $\mathrm{AC}$-representation (`ActionFrame.IsACRepresentedBy`), and class-level $\mathrm{AC}$-representation (`IsACRepresentedByClass`, `isACRepresentedByClass_of_havingness_and_enoughness`).
2. **Warehouse-gate robot scenarios (Section 2.2, Example 2.2)**:
   Two two-agent, two-state deterministic concurrent game frames (`gateScenario1` with effective delegation and `gateScenario2` with ineffective delegation) that induce identical alpha-effectivity functions across all coalitions (`gateScenario1_alphaEff_eq_gateScenario2_alphaEff`) while inducing distinct actual-effectivity functions for robot `a` (`gateScenario1_actualEff_ne_gateScenario2_actualEff`) and witnessing non-monotonicity of actual powers (`gateScenario2_actualEff_not_mono`).
3. **Eight classes of general concurrent game frames (Section 3)**:
   The grand-coalition-induced outcome condition (`ActionFrame.SatisfiesGCI`), the outcome-driven availability condition (`ActionFrame.SatisfiesODA`), general concurrent game frames (`ActionFrame.IsGCGF` and canonical constructor `ActionFrame.ofGrandOutcome`), seriality (`ActionFrame.IsSerial`), independence of agents (`ActionFrame.IsIndependent`), determinism (`ActionFrame.IsDeterministic`), the eight-element label set $\mathrm{ES}$ (`FrameClass`, `ActionFrame.IsXFrame`), and Fact 3.3 (`ActionFrame.IsGCGF.out_mono`, `ActionFrame.IsGCGF.out_eq_sUnion_av_univ`).
4. **Eight classes of $\mathrm{AC}$-representative actual neighborhood frames (Section 4.1)**:
   Empty-coalition triviality (`ActualNeighborhoodFrame.HasEmptyCoalitionTriviality`), liveness (`ActualNeighborhoodFrame.IsLive`), actual power inclusion (`ActualNeighborhoodFrame.HasPowerInclusion`), actual power decomposition (`ActualNeighborhoodFrame.HasPowerDecomposition`), $\mathrm{AC}$-representativeness (`ActualNeighborhoodFrame.IsACRepresentative`), $\mathrm{AC}$-seriality (`ActualNeighborhoodFrame.IsACSerial`), $\mathrm{AC}$-independence (`ActualNeighborhoodFrame.IsACIndependent`), $\mathrm{AC}$-determinism (`ActualNeighborhoodFrame.IsACDeterministic`), the eight neighborhood frame classes (`ActualNeighborhoodFrame.IsACXFrame`), and Facts 4.3–4.6 (`sUnion_nbhd_eq_empty`, `nbhd_eq_empty_iff`, `nbhd_empty_eq_singleton_sUnion_univ`, `sUnion_subsets_eq`), together with two-agent inhabitation and pairwise separation across all eight classes (`canonicalTwoAgentGCGF`, `exists_twoAgent_gcgf_separating`, `exists_twoAgent_acnf_separating`).
5. **Representation theorems and three-agent sharpness (Section 4.2 & Section 5)**:
   * **Actual Havingness Theorem (Theorem 4.7)**: `actual_havingness` and `actual_havingness_of_exists`, proved at full universe generality without any agent-count restriction.
   * **Actual Enoughness Theorem over Two Agents (Theorem 4.8)**: `actual_enoughness_two_agents`, `actual_enoughness` (`Nat.card AG = 2`), and `actual_enoughness_fintype` (`Fintype.card AG = 2`), formalizing the three-level cyclic local game (`Fin 3`) glued across states via state-tagged actions.
   * **Combined Class-Level Representation Theorems**: `gcgf_isACRepresentedByClass_two_agents`, `gcgf_isACRepresentedByClass`, and `gcgf_isACRepresentedByClass_fintype` across all eight classes `X : FrameClass`.
   * **Three-Agent Non-Sufficiency Remark**: `threeAgentCounterexampleNF`, an explicit three-agent (`Fin 3`), four-state (`Fin 4`) actual neighborhood frame satisfying `IsACXFrame .SI` that cannot $\mathrm{AC}$-represent any general concurrent game frame (`not_exists_gcgf_isACRepresentedBy_threeAgentCounterexampleNF`, `not_isACRepresentedByClass_threeAgent_of_hasD_eq_false`).

## Module Map

| File | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_15476/Defs.lean` | Sections 2.1–2.4, 3, 4.1 | Action frames, alpha and actual powers, actual neighborhood frames, $\mathrm{AC}$-representation, eight general concurrent game and neighborhood frame classes, Facts 3.3 and 4.3–4.6 |
| `Papers/arxiv_2610_15476/Representation.lean` | Sections 4.2, 5 | Theorem 4.7 (actual havingness), Theorem 4.8 (two-agent actual enoughness via cyclic `Fin 3` local games), and combined class-level representation theorems across $\mathrm{ES}$ |
| `Papers/arxiv_2610_15476/Examples.lean` | Example 2.2, Section 3, Section 4.2 Remark | Warehouse-gate robot scenarios, non-vacuity and pairwise separation of all eight two-agent frame classes, and three-agent counterexample |
| `Papers/arxiv_2610_15476.lean` | All sections | Umbrella module re-exporting `Defs`, `Representation`, and `Examples` |
