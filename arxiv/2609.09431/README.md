# Finite Configurations Cannot Generate a Constant Trace in Rule 30 (`arXiv:2609.09431`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Lee Condrey, *Finite Configurations Cannot Generate a Constant Trace in Rule 30* (`arXiv:2609.09431`), proved completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external megatheorems.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: Finite Configurations Cannot Generate a Constant Trace in Rule 30
- **Author**: David Lee Condrey (David L. Condrey)
- **Copyright**: Copyright © 2026 David Lee Condrey (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2609.09431](https://arxiv.org/abs/2609.09431) (`arXiv:2609.09431v1`, staged LaTeX source `zero-tail-note.tex`, dated September 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules under `Papers/arxiv_2609_09431/` and `Papers/arxiv_2609_09431.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from the source preprint (translating and mechanizing its mathematical definitions, statements, and proofs in Lean 4). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, corollaries, and structural remarks in the compiled LaTeX source `zero-tail-note.tex`:

1. **Left-permutive radius-1 cellular automata and triangular uniqueness** (`PaperLib.Dynamics.CellularAutomaton.LeftPermutive`, `Papers.arxiv_2609_09431.Defs`):
   - General theory of left-permutive ternary local rules on `ℤ → A`, finite light-cone locality, diagonal discrepancy propagation, and both full and finite-prefix triangular uniqueness.
   - Rule 30 (`Dynamics.Rule30.localRule`, `Dynamics.Rule30.step`), central trace `Tr`, finite-support set `ℱ`, Lemma `lem:unique`, and the Rule 90 contrast example `δ_{-1} + δ_1` (Figure 1).
2. **Exact constant-trace fibers** (`Papers.arxiv_2609_09431.Fibers`):
   - **Theorem 2 (`thm:fiber`, `Dynamics.Rule30.zero_trace_fiber`)**: existence, uniqueness, invariant classes `𝒞_m` (`F(𝒞_m) ⊆ 𝒞_{m-1}` for `m > 1`, `F(𝒞_1) ⊆ 𝒞_1`), leading-one alternating-tail pattern, zero right-half case, and prefix-OR closed form.
   - **Theorem 3 (`thm:onefiber`, `Dynamics.Rule30.one_trace_fiber`)**: existence, uniqueness, and universal checkerboard characterization `L_j = true ↔ j > 0 ∧ Even j`.
3. **Finite-support exclusions** (`Papers.arxiv_2609_09431.FiniteSupport`):
   - **Corollary 4 (`cor:finite`, `Dynamics.Rule30.preimage_zeroTrace_inter_finiteConfigs`, `Dynamics.Rule30.not_eventually_zero_column`)**: `Tr⁻¹(0^ℕ) ∩ ℱ = {0}`, non-extinction of nonzero finite orbits via support-endpoint expansion, and absence of eventually zero columns.
   - **Corollary 5 (`cor:constant`, `Dynamics.Rule30.not_eventually_constant_column`)**: no column of the orbit of a nonzero finite configuration is eventually constant (plus an independent proof of the all-one exclusion via Theorem 3).
4. **Sharp finite horizons and exact extremizer counts** (`Papers.arxiv_2609_09431.Horizon`):
   - **Theorem 6 (`thm:horizon`, `Dynamics.Rule30.sharp_zero_horizon`)**: sharp maximum horizon `2 ⌈w / 2⌉` on `𝒮_w` with exact extremizer count `2^w - 1`.
   - **Theorem 7 (`thm:onehorizon`, `Dynamics.Rule30.sharp_one_horizon`)**: sharp maximum horizon `q - 1 = 2 ⌊w / 2⌋ + 1` (with `q` the least even integer `> w`) on `𝒯_w` with exact extremizer count `2^w`.
   - **Corollary 8 (`cor:bothhorizon`, `Dynamics.Rule30.sharp_both_horizon`)**: combined maximum constant-prefix length `w + 2`, attained by `2^w` configurations for even `w` and `2^w - 1` for odd `w`.
   - **Appendix A (`app:repro`, `Dynamics.Rule30.appendix_table_values`)**: verification of the numerical table for `w = 1, ..., 7`.
5. **Prescribed finite traces and period-2 linear lower bound** (`Papers.arxiv_2609_09431.Conclusion`):
   - Exact left-permutive space-time inversion realizing any prescribed central trace and compatible right half (`Dynamics.Rule30.existsUnique_of_prescribed_trace`), finite-radius truncation (`Dynamics.Rule30.exists_finite_radius_matching_trace`), and the Section 5 lower bound `H(2, w) ≥ w` (`Dynamics.Rule30.periodTwo_horizon_ge`).

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| General left-permutive CAs, light cone, triangular uniqueness | `PaperLib.Dynamics.CellularAutomaton.LeftPermutive` | `Dynamics.IsLeftPermutive`, `Dynamics.radiusOneCA`, `Dynamics.centralTrace`, `Dynamics.eq_of_eq_on_nonneg_of_centralTrace_eq` |
| §1–§2 (`eq:rule30`, `eq:notation`, `lem:unique`, Fig. 1) | `Papers.arxiv_2609_09431.Defs` | `Dynamics.Rule30.step`, `Dynamics.Rule30.trace`, `Dynamics.Rule30.finiteConfigs`, `Dynamics.Rule30.eq_of_eq_on_nonneg_of_trace_eq`, `Dynamics.Rule30.rule90_symmetricImpulse_trace_eq_false` |
| §2 (`thm:fiber`, `thm:onefiber`) | `Papers.arxiv_2609_09431.Fibers` | `Dynamics.Rule30.zero_trace_fiber`, `Dynamics.Rule30.one_trace_fiber` |
| §3 (`cor:finite`, `cor:constant`) | `Papers.arxiv_2609_09431.FiniteSupport` | `Dynamics.Rule30.preimage_zeroTrace_inter_finiteConfigs`, `Dynamics.Rule30.not_eventually_zero_column`, `Dynamics.Rule30.not_eventually_constant_column` |
| §4 (`thm:horizon`, `thm:onehorizon`, `cor:bothhorizon`) & App. A | `Papers.arxiv_2609_09431.Horizon` | `Dynamics.Rule30.sharp_zero_horizon`, `Dynamics.Rule30.sharp_one_horizon`, `Dynamics.Rule30.sharp_both_horizon`, `Dynamics.Rule30.appendix_table_values` |
| §5 (Prescribed traces & `H(2, w) ≥ w`) | `Papers.arxiv_2609_09431.Conclusion` | `Dynamics.Rule30.existsUnique_of_prescribed_trace`, `Dynamics.Rule30.periodTwo_horizon_ge` |
| Paper umbrella | `Papers.arxiv_2609_09431` | Re-exports all modules above |

## Related formalizations

- [https://github.com/keithadler/rule30-constant-column-lean](https://github.com/keithadler/rule30-constant-column-lean) — Independent Lean 4 formalization referencing arXiv:2609.09431.
