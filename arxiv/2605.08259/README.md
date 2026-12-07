# `arXiv:2605.08259v1` — Multiplayer Parallel Repetition Without Dependency-Breaking and Anchoring Variables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Notice on Refuted Main Results**: In `arXiv:2605.08259v1` (`sn-article.tex`), all six Section 2 claims (`Theorem 1`, uniform `Theorem 2`, `Corollary 1`, `Theorem 3`, `Corollary 2`, and `Corollary 3`), as well as the literal statements of `Proposition 1, [10]` and `Theorem 2, [10]` in Section 1.4.1, are false under the paper's stated hypotheses. This Lean 4 formalization proves all sound definitions, supporting Section 1 properties, valid Lanzenberger–Maurer `[10]` theorems, two-player $\alpha$-anchored optimal value identity, and joint non-vacuity witnesses, and provides explicit `sorry`-free counterexample refutations of every refuted claim strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Multiplayer parallel repetition without dependency-breaking and anchoring variables: monotonic, concave amplification*
- **Author(s)**: Pete Rigas
- **Copyright**: Copyright © 2026 Pete Rigas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08259 (`arXiv:2605.08259v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Source Version & Language**: `arXiv:2605.08259v1` (`submitted 2026-05-07`, `updated 2026-05-12`, English; `sn-article.tex`).
- **Axioms**: Every theorem and refutation in `Papers/arxiv-2605.08259` compiles with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero new axioms, zero conjecture axioms, and zero external theorem axioms.
- **Sound Results Formalized**:
  - **Core Definitions (`Defs.lean`)**: `MultiplayerGame`, `QuantumStrategy` (over `Matrix.IsDensityMatrix`, `Matrix.IsPOVM`, and `Matrix.piKronecker`), `quantumCondWinProb`, `quantumWinProb`, `quantumOptimalValue`, `parallelRepetition` ($G^{\otimes n}$), `anchoredGame` ($G_\bot$), two-player and multiplayer product expectations (`twoPlayerJointExp`, `multJointExp`, `coordInnerExp`, `coordOuterExp` on `PMF` and `ProbabilityTheory.prodPMF`), `multConcave` ($\Psi_{\mathrm{Mult}}$), `diagMultConcave`, `diagMultConcaveInv`, `amplificationConstant` ($C(N,n)$), `ParamConditions`, `SingleCoordAmplification`, `AmplificationSystemOne`, and displayed bounds `(1)`–`(6)`.
  - **Concave Amplification & Anchored Values (`QuantumGames.lean`)**: monotonicity and concavity of $\Psi_{\mathrm{Mult}}$ and its diagonal restriction (`monotoneOn_multConcave`, `concaveOn_multConcave`, `strictMonoOn_diagMultConcave`, `concaveOn_diagMultConcave`, inverse identities), probability and value bounds (`quantumCondWinProb_mem_Icc`, `quantumWinProb_mem_Icc`, `quantumOptimalValue_mem_Icc`, `deterministicStrategy`), and the two-player $\alpha$-anchored optimal value identity $\omega^*(G_\bot) = 1 - (1 - \alpha)^2 (1 - \omega^*(G))$ (`omega_anchoredGame_two_player`, `sn-article.tex:601`).
  - **Lanzenberger–Maurer `[10]` Theorems (`LanzenbergerMaurer.lean`)**: valid proofs of `Theorem 1, [10]` (`theorem1_lanzenberger_maurer`), `Theorem 2, [10]` under universal coordinate quantification, concavity, and outer expectation `coordOuterExp` (`theorem2_lanzenberger_maurer`), `Theorem 3, [10]` (`theorem3_lanzenberger_maurer`), `Corollary 4, [10]` (`corollary4_lanzenberger_maurer`), `Corollary 2, [10]` (`corollary2_lanzenberger_maurer`), and existential sharpness of `Proposition 1, [10]` (`exists_sharpness_proposition1_lanzenberger_maurer`).
  - **Game Witnesses & Joint Non-Vacuity (`Nonvacuity.lean`)**: explicit finite 3-player game constructors (`singlePointGame`, `constProbGame`, `constProbStrategy`), a genuine 3-qubit GHZ entangled strategy with local dimension `2` winning with probability `1` against all deterministic strategies bounded by `7 / 8` (`exists_nontrivial_quantumStrategy`), and a joint witness inhabiting all Section 2 standing hypotheses (`standingHypotheses_inhabited`) on a non-degenerate game with `0 < quantumOptimalValue G < 1`.
- **Expository & Concluding Notes**: Sections 1.4.2–1.4.4 contain expository `O(·)`/`Ω(·)` summaries of prior results `[2,3,4]` (`Theorem 5.6, [3]`, `Lemma 5.12`, `Lemma 5.5`, `Lemma 4.6`), unrefereed preprints `[20]` (`arXiv:2507.03035`, quoting `Theorem 4`, `Lemma 1`, and `Theorem 1–3` without quantitative relational statements) and `[24]` (`arXiv:2603.06645`), and a passage citing `[30]` (`sn-article.tex:625-653`) which is absent from the bibliography `[1]–[24]`. The Conclusion (`sn-article.tex:1959-1962`) claims an optimal-value decay rate `(exp[-N q_i] + N H_i)^{-1}`, repeating the refuted lower bound of `Theorem 1`.

## Module Map

- [`Papers/arxiv_2605_08259.lean`](Papers/arxiv_2605_08259/): Public root umbrella importing all five modules.
- [`Papers/arxiv_2605_08259/Defs.lean`](Papers/arxiv_2605_08259/Defs.lean): Expectations, multiplayer nonlocal games, quantum strategies, `parallelRepetition`, `anchoredGame`, `multConcave`, `diagMultConcave`, `ParamConditions`, and displayed expressions `(1)`–`(6)`.
- [`Papers/arxiv_2605_08259/QuantumGames.lean`](Papers/arxiv_2605_08259/QuantumGames.lean): Monotonicity, concavity, and inverse identities for `multConcave`/`diagMultConcave`, probability/optimal-value bounds, and `omega_anchoredGame_two_player`.
- [`Papers/arxiv_2605_08259/LanzenbergerMaurer.lean`](Papers/arxiv_2605_08259/LanzenbergerMaurer.lean): Valid Section 1.4.1 `[10]` results (`Theorem 1–3`, `Corollary 2`, `Corollary 4`, existential `Proposition 1`) and counterexample refutations of the literal misstated claims.
- [`Papers/arxiv_2605_08259/Nonvacuity.lean`](Papers/arxiv_2605_08259/Nonvacuity.lean): Explicit finite game constructors (`singlePointGame`, `constProbGame`), 3-qubit GHZ entangled witness (`exists_nontrivial_quantumStrategy`), and joint non-vacuity witness (`standingHypotheses_inhabited`).
- [`Papers/arxiv_2605_08259/Refutations.lean`](Papers/arxiv_2605_08259/Refutations.lean): Direct, `sorry`-free counterexample refutations of `Theorem 1`, uniform `Theorem 2`, `Corollary 1`, `Theorem 3`, `Corollary 2`, and `Corollary 3` under standard Lean axioms.
- [Formalization Notes](#formalization-notes): Detailed source discrepancy log referencing `sn-article.tex` line numbers and formal Lean 4 counterexamples.

## Formalization Notes

This document logs mathematical claims in `sn-article.tex` (`arXiv:2605.08259v1`) that are false or misstated under the paper's standing assumptions, together with the corresponding `sorry`-free Lean 4 disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2605_08259`, preserving all stated hypotheses on genuine finite multiplayer games and quantum strategies.

### Section 2 Main Results (`sn-article.tex:1118-1957`)

1. **Theorem 1 (`sn-article.tex:1131-1136`, `arXiv:2605.08259v1`)**
   - **Claim**: Under `ParamConditions` (`N ≤ n`, distinct `ε_i, δ_i ∈ (0, 1]`, `0 < q_i < n! ln(ε_i^{-1}) (∏_{j ≠ i} δ_j)^N`) and concave monotone `ψ_i` satisfying `(1)`, both the parallel-repetition optimal value `ω*(G^{⊗ n})` and `(ω*(G))^n` are bounded below by `(1 - ε_i) δ_i / (exp(-N q_i) + N H_i)` for every `H_i ≥ 0`.
   - **Discrepancy**: False as stated. A lower bound on the game value does not follow from upper bounds `(1)` on `E[μ_S]` or from parameter inequalities, and `(1 - ε_i) δ_i / (exp(-N q_i) + N H_i) > 0` whenever `ε_i < 1` and `δ_i > 0`:
     - **Zero-value games** (`Papers.arxiv_2605_08259.not_main_theorem1_of_zero_game`): for every `0 < N ≤ n`, a game whose acceptance predicate is identically `false` has `ω*(G^{⊗ n}) = (ω*(G))^n = 0` and satisfies `(1)` trivially with `ψ_i(t) = min(t / B, 1)`, strictly violating the positive RHS.
     - **Positive non-degenerate games** (`Papers.arxiv_2605_08259.not_main_theorem1_of_positive_game`): for `N = n = 3`, a `singlePointGame` with `r = (1/10, 1/10, 1/10)` has `0 < ω*(G) = 1/1000 < 1` and `ω*(G^{⊗ 3}) = 10^{-9}`, satisfies `SingleCoordAmplification` and `AmplificationSystemOne` for every quantum strategy `S`, and satisfies `ω*(G^{⊗ 3}) = (ω*(G))^3 = 10^{-9} < 7/100 ≤ RHS` for all `0 ≤ H_i ≤ 1`.
     - **Inverted direction also fails** (`Papers.arxiv_2605_08259.not_main_theorem1_reversed`): reversing `≥` to `≤` fails on `singlePointGame` with `r = (9/10, 9/10, 9/10)`, where `ω*(G) = 729/1000 ∈ (0, 1)` and `ω*(G^{⊗ 3}) = (729/1000)^3 > 3/100 ≥ RHS` for all `H_i ≥ 0`.
   - **Downstream results not formalized**: None (`Theorem 2`, `Corollary 1`, `Theorem 3`, `Corollary 2`, and `Corollary 3` in Section 2 are each independently refuted below rather than wrapped conditionally; Section 2 contains no further results).

2. **Theorem 2 (`sn-article.tex:1142`, `(2)` at `sn-article.tex:312`, `arXiv:2605.08259v1`)**
   - **Claim**: Under the standing hypotheses, `E[μ] ≤ C · ineqTwoSup N ε δ` for a constant `C > 0`.
   - **Discrepancy**:
     - If `C` is allowed to depend on the instance `(p, μ, ε, δ)`, the inequality holds trivially by `C := (ineqTwoSup N ε δ)⁻¹` since `E[μ] ≤ 1` (`Papers.arxiv_2605_08259.main_theorem2_per_instance_trivial`).
     - If `C > 0` is uniform across instances (`Papers.arxiv_2605_08259.not_main_theorem2_universal`), the bound is false. On `singlePointGame` with `r_i = s = min(1 / (33 C + 10), 1/100)`, `ε = (s^2, 2 s^2, 3 s^2)`, `δ = (4 s^2, 5 s^2, 6 s^2)`, `q = s^{12}`, and `ψ_i(t) = min(t / (16 s^4), 1)`, all standing hypotheses hold while `E[μ] = s^3 > C · (32 s^4) ≥ C · ineqTwoSup 3 ε δ`.
   - **Downstream results not formalized**: None (all remaining Section 2 results are independently refuted).

3. **Corollary 1 (`sn-article.tex:1149`, `(3)` at `sn-article.tex:344`, `sn-article.tex:1624`, `sn-article.tex:1688`, `arXiv:2605.08259v1`)**
   - **Claim**: `E[μ] ≤ C(N, n) (Ψ^{-1}[2^{-N} sup_i E[ψ_i(E_{Q_i}[μ])]])^{2^N}` with the explicit inverse formula `explicitLogInv` (`∏_i (-q_i^{-1} log_2(-N + y))`).
   - **Discrepancy**:
     - **Domain/sign error in `log_2` argument** (`Papers.arxiv_2605_08259.not_main_corollary1_range`): whenever `N ≥ 2`, `0 ≤ μ ≤ 1`, and `ψ_i(t) ≤ 1` on `[0, 1]`, `2^{-N} ineqThreeSup ≤ 1/4 < N - 1`, so `-N + 2^{-N} ineqThreeSup < 0` lies strictly outside the positive domain of `log_2`.
     - **False inequality under all three inverse candidates** (`Papers.arxiv_2605_08259.not_main_corollary1_counterexample`): on `constProbGame` with `p_i = 1/2`, constant conditional win probability `μ ≡ 2/25`, `ε = (1/10, 11/100, 3/25)`, `δ = (97/100, 49/50, 99/100)`, `q ≡ 4`, and `ψ_i = id`, all standing hypotheses hold with `y = 1/100`, `-3 + y = -299/100 < 0`, and `21 · (inv_cand q y)^8 < 2/25 = E[μ]` for `explicitLogInv`, sign-corrected `explicitLogInvCorrected`, and the actual diagonal inverse `diagMultConcaveInv`.
   - **Proof-text error (`sn-article.tex:1613-1739`)**: The proof applies continuous differentiation and L'Hôpital's rule with respect to the discrete integer parameter `N` and evaluates `log_2(-N + ...)` on a negative argument.
   - **Downstream results not formalized**: None (all remaining Section 2 results are independently refuted).

4. **Theorem 3 (`sn-article.tex:1158`, `(6) < (4)` at `sn-article.tex:374`, `arXiv:2605.08259v1`)**
   - **Claim**: `E[μ]` (`(6)`) is strictly bounded above by `(4)` (`∏_{distinct tuples} ∑ ε_{i'_r} + ∑_{distinct tuples} ∑ δ_{i'_r}`).
   - **Discrepancy** (`Papers.arxiv_2605_08259.not_main_theorem3`): False under both tuple interpretations (`ineqFourRhs` over injective `Fin 3 → Fin 3` tuples and `ineqFourRhsAdj` over adjacent-distinct tuples). On `singlePointGame` with `r ≡ 1/10`, `ε = (1/50, 3/100, 1/25)`, `δ = (10^{-8}, 2·10^{-8}, 3·10^{-8})`, `q ≡ 10^{-50}`, and `ψ_i(t) = min(t / (2·10^{-16}), 1)`, all standing hypotheses hold while both `ineqFourRhs 3 3 ε δ < 1/1000 = E[μ]` and `ineqFourRhsAdj 3 3 ε δ < 1/1000 = E[μ]`.
   - **Notation note (`sn-article.tex:374`)**: `(4)` prints `e_{i'_{...}}` in place of `ϵ_{i'_{...}}`.
   - **Downstream results not formalized**: None (`Corollary 2` and `Corollary 3` are independently refuted).

5. **Corollary 2 (`sn-article.tex:1164`, `(6) < (5)` at `sn-article.tex:377`, `arXiv:2605.08259v1`)**
   - **Claim**: `E[μ] < sup_{distinct tuples} (∏_{r_1, r_2} δ_{i'_{r_1}} ε_{i'_{r_2}})^N` (`(6) < (5)`).
   - **Discrepancy** (`Papers.arxiv_2605_08259.not_main_corollary2`): False. On `constProbGame` with `μ ≡ 1/4`, `ε = (1/2, 11/20, 3/5)`, `δ = (7/10, 3/4, 4/5)`, `q ≡ 1/100`, and `ψ_i = id`, all standing hypotheses hold while `ineqFiveRhs 3 3 ε δ ≤ (1/2)^{27} < 1/4 = E[μ]`.
   - **Downstream results not formalized**: None (`Corollary 3` is independently refuted).

6. **Corollary 3 (`sn-article.tex:1169`, `(1)` at `sn-article.tex:203-214`, `arXiv:2605.08259v1`)**
   - **Claim**: `ParamConditions` and the stated conditions on `ψ_i` imply the system `(1)` (`AmplificationSystemOne`).
   - **Discrepancy**:
     - `ParamConditions` alone imposes no coupling between `(G, S, μ)` and `(ε, δ)` (`Papers.arxiv_2605_08259.not_main_corollary3`, instantiated at `μ ≡ 1`).
     - Even with `SingleCoordAmplification` added for unnormalized concave monotone `ψ_i(t) = 10 t`, `(1)` fails at `k = 2` (`Papers.arxiv_2605_08259.not_main_corollary3_with_singleCoord_unbounded`) because the LHS of `(1)` takes a `k`-fold product of `ψ` (`(10 · 1/2)^2 = 25`) whereas the RHS scales linearly in `ψ` (`≤ 20 / √2`).
   - **Downstream results not formalized**: None (end of Section 2).

### Section 1.4.1 Discrepancies (`sn-article.tex:449-539`)

1. **Proposition 1, `[10]` (`sn-article.tex:515-528`, `arXiv:2605.08259v1`)**
   - **Discrepancy**: The paper states Proposition 1 without its existential quantifier ("for every ... > ε ε'"), yielding a false universal statement (`Papers.arxiv_2605_08259.not_proposition1_literal`, refuted by `μ ≡ 0`). The intended existential sharpness result of Lanzenberger–Maurer `[10]` holds and is proved in `Papers.arxiv_2605_08259.exists_sharpness_proposition1_lanzenberger_maurer`.

2. **Theorem 2, `[10]` (`sn-article.tex:467-481`, `arXiv:2605.08259v1`)**
   - **Discrepancy**: The paper's summary fixes a single coordinate `i`, omits concavity of `ψ_i`, and writes the inner expectation over `X_1 × ⋯ × X_n` inside `ψ_i`. The literal statement is refuted under all standing positivity assumptions by `Papers.arxiv_2605_08259.not_theorem2_lanzenberger_maurer_literal`, fixed-index insufficiency even with concavity restored is refuted by `Papers.arxiv_2605_08259.not_theorem2_lanzenberger_maurer_concave_fixed`, and `Papers.arxiv_2605_08259.exists_counterexample_coordInnerExp_theorem2` shows at `n = 3` that the inner expectation `coordInnerExp` cannot replace the outer marginal expectation `coordOuterExp`. The valid multiplayer theorem with universal `i`, concave nondecreasing `ψ_i`, and `coordOuterExp` is proved in `Papers.arxiv_2605_08259.theorem2_lanzenberger_maurer`.

3. **Theorem 1, `[10]` (`sn-article.tex:456`, `arXiv:2605.08259v1`)**
   - **Discrepancy**: The second hypothesis prints `ψ'[δ]` instead of `ψ'[δ']` (both `δ` and `δ'` appear in the conclusion `ε ε' + δ + δ'`). The implication remains valid with `ψ'[δ]` as formalized in `Papers.arxiv_2605_08259.theorem1_lanzenberger_maurer`.

### Minor Source & Editorial Notes

- **Equation `(1)` indices (`sn-article.tex:207, 213`)**: The `k`-player system writes `ψ'_{k-1}(E_{Q_k})` on the third displayed inequality (`L207`) and `ϵ_j ψ'_k` (`L213`); the general `k`-player quantifier in `AmplificationSystemOne` captures the intended `r`-indexed system for `2 ≤ k ≤ N`.
- **Uncited bibliography key `[30]` (`sn-article.tex:625-653`)**: The background note cites `[30]`, whereas the bibliography runs `[1]–[24]`.
- **Conclusion (`sn-article.tex:1959-1962`)**: Asserts optimal-value decay of order `(exp[-N q_i] + N H_i)^{-1}`, mirroring the refuted lower bound of `Theorem 1`.
