# Deterministic Bandwidth of Finite Languages (`arXiv:2608.24246`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Deterministic Bandwidth of Finite Languages*
- **Author(s)**: Da-Jung Cho, Szilárd Zsolt Fazekas, Max Wiedenhöft
- **Copyright**: Copyright © 2026 Da-Jung Cho, Szilárd Zsolt Fazekas, Max Wiedenhöft (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24246 (`arXiv:2608.24246v1`); DOI: https://doi.org/10.4204/EPTCS.451.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, theorems, propositions, corollaries, examples, and
resolved questions from *Deterministic Bandwidth of Finite Languages* (`arXiv:2608.24246`,
`main.tex`) unconditionally under standard Lean axioms.

The formalization builds directly on upstream libraries:

- **`Mathlib`**: `Language`, `DFA`, `Finset`, `Fintype`, `Equiv`, and `Nat.ceil`.
- **`Cslib`**: `Cslib.Automata.εNA.FinAcc`, `Cslib.Automata.NA.FinAcc`, `Cslib.Automata.DA.FinAcc`,
  `Cslib.Automata.Acceptor`, and `Cslib.Language.NerodeCongruence`.
- **`CslibFrontier`**: `CslibFrontier.Computability.WordRAM` (`WordRAM.Code`, `WordRAM.Program`,
  `WordRAM.ExecWithin`, `WordRAM.UniformDecidableInTime`, `WordRAM.logWidth`) for the
  machine-checked polynomial-time Word RAM decision procedure for bandwidth-1 recognizability
  (Theorem `bandwidth1DFA`).

All declarations live in `namespace Papers.arxiv_2608_24246` and are re-exported by
`Papers/arxiv_2608_24246.lean`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_24246.lean` | Public umbrella exporting all 10 submodules. |
| `Papers/arxiv_2608_24246/Defs.lean` | `PartialDFA`, upstream bridges to `Mathlib.DFA` and `Cslib.Automata.{DA,NA,εNA}.FinAcc`, `circularDist`, `HasNFABandwidth` (Def. 1), `PartialDFA.HasBandwidth` (Def. 2), `dfaBandwidthClass` ($\mathcal{L}_{d, k}$), `finiteDFABandwidthClass` ($\mathcal{L}_{f, k}$), `dfaBandwidth` (Def. 3), and base cases $\mathrm{bw}_{\mathrm{DFA}}(\emptyset) = \mathrm{bw}_{\mathrm{DFA}}(\{\varepsilon\}) = 1$. |
| `Papers/arxiv_2608_24246/Hierarchy.lean` | Palindrome witness language $L_{f, k} = \{a^i b^{k^2} a^i \mid 1 \le i \le k\}$, explicit $k$-BW-DFA construction, cut-crossing lower bound, strict hierarchies $\mathcal{L}_{f, k - 1} \subsetneq \mathcal{L}_{f, k}$ (Prop. 2) and $\mathcal{L}_{d, k - 1} \subsetneq \mathcal{L}_{d, k}$ (Corollary), and answers to Questions 1 and 3. |
| `Papers/arxiv_2608_24246/MinimalDFA.lean` | Left quotients bridged to `Cslib.Language.NerodeCongruence`, trimness (`PartialDFA.IsTrim`), minimal partial DFAs (`PartialDFA.IsMinimalPartialDFA`), uniqueness up to isomorphism (`PartialDFA.IsMinimalPartialDFA.iso`), acyclicity (`PartialDFA.IsMinimalPartialDFA.acyclic`), unique terminal accepting state (`PartialDFA.IsMinimalPartialDFA.existsUnique_terminal`), and existence (`minimalPartialDFA_isMinimal`). |
| `Papers/arxiv_2608_24246/Bounds.lean` | Maximum word length `maxWordLen` ($D$), positional layers `posLayer` ($H_i$), position-unfolding upper bound `posUpperBound` ($U(L)$) and Theorem `thm:posupperbound`, residual balls `residualBall` ($B_\ell(p)$) and radius cap $|Q| - 1$, lower bound `residualBallLowerBound` ($\mathrm{LB}_{\mathrm{ball}}(L)$) and Theorem `lem:residual-ball`, Gap Theorem and $2D$-approximation corollary, and matching-bounds family $L_r$ (Example 1). |
| `Papers/arxiv_2608_24246/BandwidthOne.lean` | Positional language characterization of 1-BW-DFAs, forward/backward reachability layers (`fwdLayer`, `backLayer`), maximum-length letter sets (`maxLenLetters`), accepted lengths (`acceptedLengths`), canonical 1-BW-DFA equivalence (`isBandwidthOne_iff_eq_canonical`), and layered simulation check (`isBandwidthOne_iff_layeredCheck`). |
| `Papers/arxiv_2608_24246/BandwidthOneProgram.lean` | Input encoding (`FiniteDFAInput`, `encode`) with adapters `ofDFA` (`Mathlib.DFA`) and `ofDAFinAcc` (`Cslib.Automata.DA.FinAcc`), disjoint memory layout (`bAcc`..`memEnd`), and register file (`BW1Reg`). |
| `Papers/arxiv_2608_24246/BandwidthOneWordRAMFwd.lean` | Shared Word RAM memory/flag invariants and verified structured code for Phases 1–3 (`codeSetup`, `codeFwd`, `codeMaxLen`). |
| `Papers/arxiv_2608_24246/BandwidthOneWordRAMBack.lean` | Verified structured Word RAM code for Phases 4–5 (`codeBack`, `codeLetters`). |
| `Papers/arxiv_2608_24246/BandwidthOneWordRAMEquiv.lean` | Verified structured Word RAM code for Phase 6 (`codeEquivStep`). |
| `Papers/arxiv_2608_24246/BandwidthOneWordRAM.lean` | Verified structured Word RAM code for Phase 7 (`codeEquivCheck`) and complete decider `bandwidth1Decider`, correctness and time bounds (`bandwidth1Decider_answers`, `bandwidth1Decider_decidesInTime`), Theorem `bandwidth1DFA` (`bandwidth1DFA_uniformDecidableInTime`, `bandwidth1DFA_uniformDecidableInTime_quadratic`, `bandwidth1DFA_uniformDecidableInTime_nonemptyAlphabet`), total-DFA corollaries (`bandwidth1DFA_decides_ofDFA`, `bandwidth1DFA_decides_ofDAFinAcc`), and positive/negative non-vacuity witnesses (`singleLetterInput_isBandwidthOne`, `eqPairInput_not_isBandwidthOne`). |

## Formalized Results (Source-to-Lean Correspondence)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_24246.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (`definition:k-bandwidth-NFA`, L140–142) | `HasNFABandwidth` (on `Cslib.Automata.εNA.FinAcc`) | `Defs` |
| Definition 2 (`definition:k-bandwidth-DFA`, L146–148) | `PartialDFA.HasBandwidth`, `PartialDFA.hasBandwidth_iff` | `Defs` |
| Language classes $\mathcal{L}_{d, k}$, $\mathcal{L}_{f, k}$ (L188, L194) | `IsBandwidthDFALanguage`, `dfaBandwidthClass`, `finiteDFABandwidthClass` | `Defs` |
| Question 1 (L156–160, negative answer) | `no_uniform_finite_dfa_bandwidth` | `Hierarchy` |
| Question 3 (L178–180, positive answer) | `exists_finite_language_dfaBandwidth_eq` | `Hierarchy` |
| Corollary: $\mathcal{L}_{d, k - 1} \subsetneq \mathcal{L}_{d, k}$ for $k \ge 2$ (L190–192) | `dfaBandwidthClass_ssubset`, `dfaBandwidthClass_ssubset_bool` | `Hierarchy` |
| Proposition 2 (`proposition:dfa-bandwidth-finite-hierarchy`, L196–198) | `finiteDFABandwidthClass_ssubset`, `finiteDFABandwidthClass_ssubset_bool`, `dfaBandwidth_palindromeLang` | `Hierarchy` |
| Theorem `bandwidth1DFA` (L403–407): $O(\lvert Q \rvert^3 \lvert \Sigma \rvert)$ decidability of bandwidth 1 | `bandwidth1DFA_uniformDecidableInTime`, `bandwidth1DFA_uniformDecidableInTime_nonemptyAlphabet`, `bandwidth1DFA_uniformDecidableInTime_quadratic`, `bandwidth1Decider_decidesInTime`, `bandwidth1DFA_decides_ofDFA`, `bandwidth1DFA_decides_ofDAFinAcc` | `BandwidthOneWordRAM` |
| Positional characterization of 1-BW-DFAs (L416–489) | `positionalLang_eq_biUnion`, `isBandwidthOne_iff_eq_canonical`, `isBandwidthOne_iff_layeredCheck` | `BandwidthOne` |
| Trivial base cases $\mathrm{bw}_{\mathrm{DFA}}(\emptyset) = \mathrm{bw}_{\mathrm{DFA}}(\{\varepsilon\}) = 1$ (L499) | `dfaBandwidth_zero`, `dfaBandwidth_one` | `Defs` |
| Unique minimal partial DFA, acyclicity, unique terminal state $f$ (L503–508) | `minimalPartialDFA_isMinimal`, `PartialDFA.IsMinimalPartialDFA.iso`, `PartialDFA.IsMinimalPartialDFA.acyclic`, `PartialDFA.IsMinimalPartialDFA.existsUnique_terminal` | `MinimalDFA` |
| Definition 3: $\mathrm{bw}_{\mathrm{DFA}}(L)$ (L544–547) | `dfaBandwidth`, `isBandwidthDFALanguage_dfaBandwidth` | `Defs` |
| Theorem `thm:posupperbound` (L549–567): $\mathrm{bw}_{\mathrm{DFA}}(L) \le U(L)$ | `dfaBandwidth_le_posUpperBound`, `exists_isBandwidthDFALanguage_of_finite` | `Bounds` |
| Residual-ball radius stabilization at $\lvert Q \rvert - 1$ (L863) | `residualBall_eq_of_ge_card_sub_one` | `Bounds` |
| Theorem `lem:residual-ball` (L753–763): $\mathrm{LB}_{\mathrm{ball}}(L) \le \mathrm{bw}_{\mathrm{DFA}}(L)$ | `residualBallLowerBound_le_dfaBandwidth` | `Bounds` |
| Gap Theorem (L809–817) and $2D$-approximation (L863) | `bounds_gap_theorem`, `posUpperBound_le_two_mul_maxWordLen_mul_lowerBound` | `Bounds` |
| Example 1 (`ex:1`, L865–946): matching bounds $U(L_r) = \mathrm{bw}_{\mathrm{DFA}}(L_r) = \mathrm{LB}_{\mathrm{ball}}(L_r) = r$ | `matchingMinDFA_isMinimal`, `matchingLang_bounds_eq` | `Bounds` |

## Implementation Notes

- **Word RAM complexity bound for Theorem `bandwidth1DFA`**: The explicit `CslibFrontier.Computability.WordRAM`
  decider `bandwidth1Decider` runs in at most `80 * |Q|^2 * |Σ| + 244 * |Q|^2` instructions (and
  `325 * |Q|^2 * (|Σ| + 1)` steps including halt), which sharpens the paper's $O(|Q|^3 |\Sigma|)$
  bound and yields the stated $O(|Q|^3 |\Sigma|)$ theorem directly (`bandwidth1DFA_uniformDecidableInTime`,
  `bandwidth1DFA_uniformDecidableInTime_nonemptyAlphabet`). It accepts arbitrary finite-language
  partial DFAs directly without requiring trimness or acyclicity preprocessing, and covers total
  `Mathlib.DFA` and `Cslib.Automata.DA.FinAcc` inputs via `ofDFA` and `ofDAFinAcc`.
- **Empty alphabet convention**: When $|\Sigma| = 0$, the uniform theorem uses the bound
  `325 * |Q|^3 * (|Σ| + 1)` so the time budget stays nonzero on empty alphabets; over nonempty
  alphabets (`0 < |Σ|`), `bandwidth1DFA_uniformDecidableInTime_nonemptyAlphabet` gives the literal
  bound `325 * |Q|^3 * |Σ|`.
