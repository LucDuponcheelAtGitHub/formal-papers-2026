# Repetition in Permutation Wordle (`arXiv:2601.05971`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aurora Hiveley, *Repetition in Permutation Wordle*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Aurora Hiveley, *Repetition in Permutation Wordle* (`arXiv:2601.05971`, *Discrete Math Letters*, Vol. 17, 2026, pp. 93–100; compiled LaTeX source `main.tex`). All counterexamples below satisfy the paper's standing assumptions (`Strategy` with derangement components for `2 ≤ k ≤ n`, together with right- or left-inductivity where relevant) and are formally verified in [Errata.lean](Papers/arxiv_2601_05971/Errata.lean).

Below, 1-based list indices `1, ..., n` from the preprint correspond to 0-based `Fin n` indices `0, ..., n - 1` in Lean (`guessSeq S ω t` denotes guess `γ_{t + 1}`, so `t = 0` is the initial guess `γ_1 = id`).

---

### 1. Wraparound adjacency, Step (3) set complement, and the `n = 4` all-`2` case in `alg:2s` and `prop:2s`

- **Source location**: `arXiv:2601.05971`, Section 2.2, Algorithm 1 (`\label{alg:2s}`, lines 146–162) and Proposition 4 (`\label{prop:2s}`, lines 166–178); see also Section 2.4 (line 284).
- **Note**: Three literal issues arise in `alg:2s` and `prop:2s`:
  1. **Wraparound adjacency in Step (1)**: Step (1) checks only `(i - 1) ∉ K` as `i` runs over `[n]`, with a special case setting `K = {n}` only when `D[1] = D[n] = 2` and `D[j] ≠ 2` for all `j ∈ {2, ..., n - 1}`. When `D[1] = D[n] = 2` *and* at least one intermediate index also has displacement `2`, the special case does not trigger, so Step (1) adds both `1` and `n` (`0` and `n - 1` in 0-based `Fin n`), placing cyclically adjacent indices in `K` (and hence in `J₂ = K + 1`). When an element at `n` jumps forward past *two* adjacent locked entries in `J₂`, the literal construction can fail to repeat incorrect entries.
  2. **Incorrect set `L` in Step (3)**: Step (3) writes `L = {1, ..., n} \ K` (`(K)ᶜ`) instead of `L = {1, ..., n} \ (K + 1)` (`(K + 1)ᶜ = J₂ᶜ`). Because Step (2) locks indices `i + 1 ∈ K + 1`, shifting `Kᶜ` overwrites elements already placed in Step (2) while omitting elements of `K`.
  3. **Omitted `n = 4, D = [2, 2, 2, 2]` exclusion in `prop:2s`**: `prop:2s` literally asserts that `alg:2s` works for any derangement `S[n]` with `2 ∈ D` (implicitly assuming `4 ≤ n` and right-inductivity of `S`), omitting the exclusion of `n = 4, S[4] = [3, 4, 1, 2]` (`D = [2, 2, 2, 2]`). Section 2.4 (line 284) later notes an obstruction for `S[4] = [3, 4, 1, 2]`, and on that input the literal `alg:2s` (`K = {1}`, `J₂ = {2}`) produces `[1, 4, 2, 3]` (fixing `1`), while line 284's prose illustration `[3, 1, 2, 4]` (setting `ω[1] = 3` instead of `ω[2] = 4`) fixes `4`.
- **Lean counterexamples ([Errata.lean](Papers/arxiv_2601_05971/Errata.lean))**:
  - `errata2sN7Strategy` (`n = 7`, `S[7] = [5, 7, 1, 2, 6, 3, 4]`, inverse `[3, 4, 6, 7, 1, 5, 2]`, `D = [2, 2, 3, 3, 3, 6, 2]`): `errata2sN7_litSetK_eq` proves `alg2sLitSetK` picks the adjacent pair `{0, 6}`, and `errata2sN7_litOmega_not_isOffending` proves the resulting permutation terminates at `guessSeq ... 3 = ω` (guess 4) with no repeated incorrect entries (`¬ IsOffending`), whereas `errata2sN7_repaired_isOffending` succeeds with the repaired constructor.
  - `exSub2s_lit_L_wrong_collision` and `exSub2s_alg2sSetK_L_wrong_collision`: prove on the paper's `n = 4` example (`S[4] = [2, 4, 1, 3]`) that shifting `L_wrong = Kᶜ` collides with Step (2)'s locked entries while omitting an index from both `J₂` and `L_wrong`.
  - `errata2sN4Strategy` (`n = 4`, `S[4] = finRotate 4 ^ 2 = [3, 4, 1, 2]`): `errata2sN4_litOmega_fixes_zero` and `errata2sN4_litOmega_not_isOffending` prove `alg2sLitOmega` fixes `0` and is not offending.
- **Amended formalization ([DisplacementTwo.lean](Papers/arxiv_2601_05971/DisplacementTwo.lean), [CycleMultiplicity.lean](Papers/arxiv_2601_05971/CycleMultiplicity.lean))**: `alg2sKStep` checks both `(i - 1) ∉ K` and `(i + 1) ∉ K`, `alg2sOmega` shifts `L = (alg2sJ2 sn⁻¹)ᶜ`, and `alg2sOmega_spec` / `alg2sOmega_isOffending` prove correctness for `4 ≤ n`, `IsRightInductive S`, `∃ i, disp (S.component n le_rfl)⁻¹ i = 2`, and `¬ (n = 4 ∧ ∀ i, disp (S.component n le_rfl)⁻¹ i = 2)`. The excluded `n = 4, D = [2, 2, 2, 2]` case is handled by `fin4Sq_entersInfiniteLoop` / `fin4Sq_isOffending` (`ω = evenAdjSwap₁ 4 = [2, 1, 4, 3]`).

---

### 2. Omitted `D ⊄ {1, n - 1}` (existence of `e ∈ {3, ..., n - 2}`) and `4 ≤ n` hypotheses in `prop:no2s`

- **Source location**: `arXiv:2601.05971`, Section 2.3, Proposition 5 (`\label{prop:no2s}`, lines 205–207).
- **Note**: Literally, `prop:no2s` assumes only that `S` is an inductive strategy of length `n` whose `n`-th component `S[n]` is a derangement with `2 ∉ D = d(S[n]⁻¹)`. It omits the hypotheses used in the surrounding text and proof (lines 184 and 210) that `4 ≤ n` (in fact `5 ≤ n`) and `D` contains at least one entry `e ∈ {3, ..., n - 2}` (equivalently `D ⊄ {1, n - 1}` for a derangement avoiding `2`). Whenever `D ⊆ {1, n - 1}` (which always occurs for `n = 4` when `2 ∉ D`), `alg:no2s` fails or `S` has no offending permutations at all.
- **Lean counterexamples ([Errata.lean](Papers/arxiv_2601_05971/Errata.lean))**:
  - `errataNo2s_algNo2sOmega_not_isOffending`: for `errataNo2sStrategy` (`n = 4`, right-inductive, `S[4] = evenAdjSwap₁ 4 = [2, 1, 4, 3]`, `D = [1, 3, 1, 3]`), `errataNo2s_avoids_two` confirms `2 ∉ D`, yet `algNo2sOmega` equals `S[4]⁻¹`, ending the game at guess 2 without repeating any incorrect entry.
  - `errataNo2s_csRight4_counterexample`: `csRight 4` (`S[4] = [2, 3, 4, 1]`, `D = [3, 3, 3, 3]`) is right-inductive and avoids `2`, yet admits no offending permutation at all.
- **Amended formalization ([DisplacementTwo.lean](Papers/arxiv_2601_05971/DisplacementTwo.lean))**: `algNo2sOmega_spec` and `algNo2sOmega_isOffending` include `hn : 4 ≤ n`, `hS : IsRightInductive S`, `hno2 : ∀ i, (disp π i).val ≠ 2`, and `hex : ∃ i, 3 ≤ (disp π i).val ∧ (disp π i).val ≤ n - 2`.

---

### 3. Exclusion of leftward cyclic shift `csLeft` in `thm:alldupe`

- **Source location**: `arXiv:2601.05971`, Section 2, Theorem 2 (`\label{thm:alldupe}`, lines 110–112), with `CS` defined in Section 1 (`\label{sec:intro}`, lines 51–53) as the rightward cyclic shift `[[1], [2, 1], [2, 3, 1], ..., [2, 3, ..., n, 1]]`.
- **Note**: Literally, `thm:alldupe` states that any strategy not equal to `CS` (whose components are derangements) repeats incorrect information for at least one permutation. As the paper itself observes in Section 2.5 (line 293, for `n = 3`) and Section 3 (line 312), the leftward cyclic-shift strategy `[[1], [2, 1], [3, 1, 2], ..., [n, 1, ..., n - 1]]` (`csLeft n`) also never repeats incorrect information (`lem:nodupes` symmetry).
- **Lean counterexample ([Errata.lean](Papers/arxiv_2601_05971/Errata.lean))**: `errataAllDupe_csLeft_counterexample` proves that for every `n ≥ 3`, `csLeft n ≠ csRight n` while `∀ ω : Equiv.Perm (Fin n), ¬ IsOffending (csLeft n) ω`.
- **Amended formalization ([GeneralStrategies.lean](Papers/arxiv_2601_05971/GeneralStrategies.lean))**: `exists_isOffending_of_ne_cs` assumes `S ≠ csRight n` and `S ≠ csLeft n`, and `exists_isOffending_iff_ne_cs` establishes the sharp characterization `(∃ ω : Equiv.Perm (Fin n), IsOffending S ω) ↔ S ≠ csRight n ∧ S ≠ csLeft n`.

---

### 4. Step-3-only leftward adaptation in Algorithm `alg:GEN`

- **Source location**: `arXiv:2601.05971`, Section 3, Algorithm 5 (`\label{alg:GEN}`, Step 3, lines 343–345).
- **Note**: Step 3 of `alg:GEN` instructs that when `S[3] = [3, 1, 2]` (left-shifting base), one forms `D = d_ℓ(S[k]⁻¹)` and runs the casework from Sections 2.2–2.4 (`sub:2s`–`sub:1&n-1`) "adjusted to left shift on Step 3". Changing only the shift direction in Step 3 while keeping the forward-indexed locked set `K = {ι + 1, ..., ι + μ - 1}` (from `alg:no2s`, or `K + 1` from `alg:2s`) fails in general because left-shifting shifts `ι` backward to `ι - μ` rather than forward to `ι + μ`, so the resulting `ω` can acquire fixed points.
- **Lean counterexample ([Errata.lean](Papers/arxiv_2601_05971/Errata.lean))**: `algNo2sLeftStep3Only` formalizes the literal Step-3-only left-shift adaptation of `alg:no2s`. On `errataLeftStep3Strategy` (`n = 5`, left-inductive, `S[5] = [2, 1, 4, 5, 3]`, `d_ℓ(S[5]⁻¹) = [4, 1, 3, 1, 1]`), `errataLeftStep3_avoids_two` and `errataLeftStep3_has_mid_disp` verify `2 ∉ D` and `3 ∈ D`, yet `errataLeftStep3_fixes_one` and `errataLeftStep3_not_isOffending` prove that `algNo2sLeftStep3Only` fixes `1` (1-based entry `2`) and is not offending.
- **Amended formalization ([GeneralStrategies.lean](Papers/arxiv_2601_05971/GeneralStrategies.lean))**: `offendingLeftInductive` conjugates `S` by index reversal (`Strategy.revConj`), applies `offendingRightInductive` to `S.revConj`, and conjugates back via `Fin.revPerm`. By `leftDisp_revConj_eq_disp` and `isOffending_revConj_iff` ([Defs.lean](Papers/arxiv_2601_05971/Defs.lean)), this simultaneously mirrors both the anchor/locked index sets (`ι - k` / `K - 1`) and the shift direction, proved valid in `offendingLeftInductive_isOffending` and `algGen_isOffending`.

## Source & Attribution

- **Title**: *Repetition in Permutation Wordle*
- **Author(s)**: Aurora Hiveley
- **Copyright**: Copyright © 2026 Aurora Hiveley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05971 (`arXiv:2601.05971v1`); DOI: https://doi.org/10.47443/dml.2026.112; Discrete Math Letters, Vol. 17 (2026), pages 93-100
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All definitions, theorems, propositions, algorithms, and worked concrete examples in Sections 1–3 of `main.tex` are formalized inside `namespace Papers.arxiv_2601_05971`.
- **Non-formalized remarks & excluded drafts**: Section 4 (*Conclusion*) poses an open counting conjecture on the number of offending permutations of $\mathrm{CSL}$ and discusses varying strategy components mid-game in prose without formal theorems; those remarks lie outside the formal theorem inventory. Two uncompiled `\iffalse...\fi` blocks in `main.tex` are likewise excluded.
- **Statement discrepancies & repairs**: Four edge-case discrepancies in the compiled text (regarding wraparound adjacency and complement indexing in `alg:2s`/`prop:2s`, omitted hypotheses in `prop:no2s`, the missing exclusion of leftward cyclic shift in `thm:alldupe`, and unmirrored anchor sets in Step 3 of `alg:GEN`) are documented in `## Formalization Notes`, illustrated with Lean counterexamples in [Errata.lean](Papers/arxiv_2601_05971/Errata.lean), and formalized in sharp amended form in [DisplacementTwo.lean](Papers/arxiv_2601_05971/DisplacementTwo.lean) and [GeneralStrategies.lean](Papers/arxiv_2601_05971/GeneralStrategies.lean).

## Module Overview & Section Correspondence

| Module | Source sections / labels | Main mathematical content |
|:--- |:--- |:--- |
| [../arxiv-2601.05971.lean](Papers/arxiv_2601_05971/) | Umbrella | Publicly exports all six modules below |
| [Defs.lean](Papers/arxiv_2601_05971/Defs.lean) | `sec:intro`, `sec:rep`, `sub:disvec` (`def:disp`), `sec:allstrats` (`def:leftdisp`) | `Strategy`, `csRight`, `csLeft`, `IsRightInductive`, `IsLeftInductive`, `csL`, `csR`, `Strategy.prefix`, `Strategy.revConj`, `subsetPermLift`, `stepPerm`, `stepGuess`, `guessSeq`, `IsOffending`, `EntersInfiniteLoop`, `disp`, `leftDisp`, and `ex_sub_disvec_disp` |
| [CyclicShift.lean](Papers/arxiv_2601_05971/CyclicShift.lean) | `sec:rep` (`lem:nodupes`, Sec. 2 ex.), `sub:cycshift`, `alg:csl&csr` | Non-duplication and finite termination for `csRight` and `csLeft`; Section 2 length-`5` example (`exSec2_isOffending`); `offendingCsL` / `offendingCsR`; `strategy_eq_csRight_or_csLeft_of_le_three` |
| [DisplacementTwo.lean](Papers/arxiv_2601_05971/DisplacementTwo.lean) | `sub:2s` (`alg:2s`, `prop:2s`, `n = 4` ex.), `sub:no2s` (`alg:no2s`, `prop:no2s`, `n = 6` ex.) | Repaired constructors `alg2sOmega` (with cyclic non-adjacency check and `L = J₂ᶜ`) and `algNo2sOmega`, full game-trace specifications (`alg2sOmega_spec`, `algNo2sOmega_spec`), and concrete worked examples `exSub2sStrategy` and `exNo2sStrategy` |
| [CycleMultiplicity.lean](Papers/arxiv_2601_05971/CycleMultiplicity.lean) | `sub:1&n-1` (Theorem, `n = 4`/`10` exs., `alg:1&n-1`, `n = 4` square) | Cycle-type multiplicity `≥ 2` infinite-loop theorem (`entersInfiniteLoop_of_two_le_count_cycleType`), `n = 10` witness, `{1, n - 1}` displacement classification (`disp_mem_one_neg_one_classification`), `alg1AndNm1_entersInfiniteLoop`, and `fin4Sq_entersInfiniteLoop` |
| [GeneralStrategies.lean](Papers/arxiv_2601_05971/GeneralStrategies.lean) | `thm:alldupe`, `sec:allstrats` (`alg:GEN`) | Prefix/identity extension (`extendPermById`, `isOffending_extendPermById`), unified `offendingRightInductive` and reversal-conjugated `offendingLeftInductive`, `algGen`, and `exists_isOffending_iff_ne_cs` |
| [Errata.lean](Papers/arxiv_2601_05971/Errata.lean) | `alg:2s`, `prop:2s`, `prop:no2s`, `thm:alldupe`, `alg:GEN` | Compiling counterexamples on `Strategy` instances for all four literal-statement discrepancies (`errata2sN7_litOmega_not_isOffending`, `errata2sN4_litOmega_not_isOffending`, `exSub2s_lit_L_wrong_collision`, `errataNo2s_algNo2sOmega_not_isOffending`, `errataNo2s_csRight4_counterexample`, `errataAllDupe_csLeft_counterexample`, `errataLeftStep3_not_isOffending`) |

## Building & Verification

From the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2601_05971'
```
